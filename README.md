# sml-sat

[![CI](https://github.com/sjqtentacles/sml-sat/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-sat/actions/workflows/ci.yml)

A compact **DPLL SAT solver** with a **DIMACS CNF parser**, in pure Standard ML.

A CNF formula is an `int list list`: an outer list of clauses, each an inner
list of literals. A literal is a non-zero `int` whose magnitude names a variable
(`1..n`) and whose sign is the polarity — `3` is the variable, `-3` its negation.

No dependencies, no FFI, no threads, no clock, no randomness: the same inputs
always produce the same outputs under **MLton** and **Poly/ML**. The search is
deterministic.

- **DPLL** with **unit propagation** and **pure-literal elimination**, plus
  chronological backtracking (binary branch on the first unassigned literal).
- **`verify`** independently checks any returned model against the clauses.
- **DIMACS** parsing handles `c` comment lines, clauses that span lines, and
  an optional trailing `%`. `parseDimacs` skips the `p cnf V C` header without
  checking it; `parseDimacsStrict` checks it. `~2` is read as `-2`,
  because earlier versions of `toDimacs` wrote it. Any other token
  that is not an optional `-` and digits, or a literal outside
  `-(2^31-1) .. 2^31-1`, raises `Dimacs` (never `Overflow`), so parsing
  behaves identically under MLton (32-bit `int`) and Poly/ML (63-bit `int`).

- **`solveWith`**: the same DPLL on arrays (two watched literals, a trail,
  iterative backtracking, dense renumbering of sparse variables) with
  **assumptions**, a **decision budget**, **statistics** and four branching
  rules. `solveN` wraps it in `solve`'s model shape.
- **Model enumeration**: `foldModels`, `allModels`, `countModels`,
  `projectedModels`.
- **Strict DIMACS** (`parseDimacsStrict`, `toDimacsWith`) and SAT Competition
  style solver output (`showResult`, `parseResult`).
- **`Sat.Tseitin`**: linear-size CNF for arbitrary formulas, with and without
  Plaisted-Greenbaum polarity.
- **`Sat.Card`**: at-most-one (pairwise, sequential, commander), at-most /
  at-least / exactly k (sequential counter, totalizer), parity chains.

> **Scope.** This is classic DPLL — complete and sufficient for the instances
> here. Clause learning (CDCL) is intentionally out of scope. It is also
> **dependency-free** by design: there is no external parser dependency.

## API

```sml
structure Sat : sig
  type cnf = int list list
  type assignment = (int * bool) list
  exception Dimacs of string

  val numVars     : cnf -> int
  val solve       : cnf -> assignment option   (* model complete over 1..numVars *)
  val isSat       : cnf -> bool
  val verify      : cnf -> assignment -> bool
  val parseDimacs : string -> cnf
  val toDimacs    : cnf -> string

  (* ---- later additions; the six functions above are unchanged ---- *)
  exception Malformed of string
  val wellFormed : cnf -> bool                 (* no literal 0 or Int.minInt *)
  val variables  : cnf -> int list             (* distinct, ascending *)
  val satisfies  : cnf -> assignment -> bool   (* verify, in O(n log n) *)

  datatype heuristic = FirstUnassigned | DLIS | MOMS | JeroslowWang
  datatype result = SAT of assignment | UNSAT | UNKNOWN
  val solveWith :
    {assumptions : int list, maxDecisions : int option, heuristic : heuristic}
    -> cnf -> result * {decisions : int, propagations : int, conflicts : int}
  val solveFrom :                              (* counters start at the record given *)
    {decisions : int, propagations : int, conflicts : int}
    -> {assumptions : int list, maxDecisions : int option, heuristic : heuristic}
    -> cnf -> result * {decisions : int, propagations : int, conflicts : int}
  val solveN : int -> cnf -> assignment option (* model complete over 1..n *)

  val foldModels      : (assignment * 'a -> 'a) -> 'a -> cnf -> 'a
  val allModels       : cnf -> assignment list
  val countModels     : cnf -> IntInf.int
  val projectedModels : int list -> cnf -> assignment list

  val parseDimacsStrict : string -> {numVars : int, numClauses : int, clauses : cnf}
  val toDimacsWith : {numVars : int} -> cnf -> string
  val toLits       : assignment -> int list
  val fromLits     : int list -> assignment
  val showResult   : assignment option -> string   (* "s SATISFIABLE\nv 1 -2 0\n" *)
  val parseResult  : string -> assignment option

  structure Tseitin : sig
    datatype fm = Var of int | Not of fm | And of fm list | Or of fm list
                | Imp of fm * fm | Iff of fm * fm | Xor of fm * fm
    val eval   : (int -> bool) -> fm -> bool
    val maxVar : fm -> int
    val encode     : {next : int} -> fm -> {clauses : cnf, root : int, next : int}
    val encodePG   : {next : int} -> fm -> {clauses : cnf, root : int, next : int}
    val assertFm   : {next : int} -> fm -> {clauses : cnf, next : int}
    val assertFmPG : {next : int} -> fm -> {clauses : cnf, next : int}
  end

  structure Card : sig
    type enc = {next : int} -> int list -> {clauses : cnf, next : int}
    val atLeastOne : enc          val exactlyOne : enc
    val atMostOne  : enc          (* pairwise up to 5 literals, else sequential *)
    val atMostOnePairwise : enc   val atMostOneSequential : enc
    val atMostOneCommander : enc
    val atMostK : int -> enc      val atLeastK : int -> enc      val exactlyK : int -> enc
    val atMostKTotalizer : int -> enc
    val atLeastKTotalizer : int -> enc
    val exactlyKTotalizer : int -> enc
    val totalizer : {next : int} -> int list -> {clauses : cnf, outputs : int list, next : int}
    val xorChain : bool -> enc    (* true = an odd number of the literals *)
  end
end
```

`solve` returns a **complete** assignment over variables `1..numVars` (any
variable the search left free is reported as `true`), so a returned model can be
handed straight back to `verify`.

`numVars` is the largest literal magnitude, so it is the variable count only
when the variables are numbered `1..n` without gaps. `solve` builds a model of
`numVars` entries: `solve [[2147483647]]` runs out of memory. `solveWith`
renumbers internally and returns a model over the variables that occur.

### The array engine

`solveWith` and `solveN` run the same algorithm as `solve` (DPLL, no clause
learning) on arrays. The original `solve`, `isSat` and `verify` are untouched
and still re-simplify the clause list at every node, so existing callers get
exactly the models they got before. A returned model may differ between the
two engines; both verify.

- **assumptions** are literals held true for one call. They are decided first
  and never flipped, so `UNSAT` means "unsatisfiable under the assumptions".
- **maxDecisions** `SOME k` returns `UNKNOWN` when a (k+1)-th branching
  decision would be needed.
- **statistics** stop at 2^31-1 under both compilers; a longer run goes on and
  reports that number. A `maxDecisions` above it is read as 2^31-1.
- **`solveFrom`** is `solveWith` with the counters starting at the record
  given. Pass each call's statistics to the next, and `maxDecisions` limits
  the series of calls as a whole.
- **heuristic**: `FirstUnassigned`; `JeroslowWang` (two-sided, computed once
  from the input with exact integer weights); `DLIS` and `MOMS`, which re-read
  the formula at every decision and so cost O(formula) per decision.
- `Malformed` is raised on a literal `0` or `Int.minInt`. The original
  functions do not check: `solve [[0]]` still returns `SOME []`.

Measured with MLton on one machine (Apple silicon), CPU time for the whole
batch; these are single runs, not a benchmark suite:

| instances | `solve` | `solveWith FirstUnassigned` | `DLIS` | `MOMS` | `JeroslowWang` |
|---|---:|---:|---:|---:|---:|
| 20 random 3-SAT, 50 variables, 213 clauses | 605 ms | 5 ms | 2 ms | 2 ms | 2 ms |
| 10 random 3-SAT, 100 variables, 426 clauses | not run | 906 ms | 120 ms | 21 ms | 24 ms |
| PHP(7,6) | 43 ms | under 1 ms | 2 ms | 2 ms | under 1 ms |
| PHP(9,8) | not run | 138 ms | 440 ms | 455 ms | 133 ms |
| unit chain, 2,000 variables | 15,445 ms | under 1 ms | under 1 ms | under 1 ms | under 1 ms |
| unit chain, 20,000 variables | not run | 7 ms | 10 ms | 6 ms | 14 ms |

Without clause learning, pigeonhole instances and random 3-SAT near the
threshold still grow exponentially.

### Enumeration

`foldModels`, `allModels`, `countModels` and `projectedModels` work over the
variables that **occur** in the formula (`variables cnf`), not `1..numVars`.
They walk the search tree once and backtrack after each model; no blocking
clauses are added. `countModels` adds `2^k` for a branch on which every clause
is already satisfied and `k` variables are still free, so a formula with many
unconstrained variables is counted without listing its models. There is no
component caching: the cost is the size of the DPLL tree.

### Encodings

`Tseitin` and `Card` take `{next}`, the first unused variable number, and hand
back the `next` to use for the following call. Threading it is the caller's
job: two calls given the same `next` share their new variables.

`Tseitin.encode` preserves the number of models (each input assignment extends
in exactly one way); `encodePG` emits fewer clauses and only guarantees
`root -> formula`, which is what asserting `root` needs. Neither recurses on
the formula, so nesting depth is not limited by the stack.

`Card` treats its list as a multiset of literals. The pairwise, commander,
totalizer and parity encodings determine their new variables uniquely; the
sequential counter (Sinz 2005) does not, so count its models with
`projectedModels` over the inputs. Sources: Sinz, CP 2005 (sequential
counter); Klieber and Kwon, CFV 2007 (commander); Bailleux and Boufkhad,
CP 2003 (totalizer); Plaisted and Greenbaum, 1986 (polarity).

## Example

```sml
val cnf = Sat.parseDimacs "p cnf 3 2\n1 2 -3 0\n-1 0\n"   (* [[1,2,~3],[~1]] *)
val SOME m = Sat.solve cnf
val true   = Sat.verify cnf m

val false  = Sat.isSat [[1], [~1]]                        (* {x} & {~x} -> UNSAT *)
val false  = Sat.isSat [[1], [2], [~1, ~2]]               (* PHP(2,1)   -> UNSAT *)

(* assumptions, a budget and statistics *)
val (Sat.SAT m', {decisions, ...}) =
  Sat.solveWith {assumptions = [~1], maxDecisions = SOME 1000,
                 heuristic = Sat.JeroslowWang} [[1, 2], [~2, 3]]

(* how many models, and which values of x1 and x2 can be completed *)
val n  = Sat.countModels [[1, 2], [~2, 3]]                (* 4 *)
val ps = Sat.projectedModels [1, 2] [[1, 2], [~2, 3]]

(* a formula to CNF, then "exactly two of x1..x4" on top of it *)
local open Sat.Tseitin in
val {clauses = c1, next} = assertFm {next = 5} (Imp (Xor (Var 1, Var 2), Var 3))
end
val {clauses = c2, next} = Sat.Card.exactlyK 2 {next = next} [1, 2, 3, 4]
val answer = Sat.solveN (next - 1) (c1 @ c2)
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
Parsing DIMACS:
  variables : 4
  clauses   : 5
  formula   : (1 | 2) & (-2 | 3) & (-3 | 4) & (-1 | 4) & (2 | -4)

Solving with DPLL:
  SAT, model = [x1=true, x2=true, x3=true, x4=true]
  verify    = true

Pigeonhole PHP(2,1) -- two pigeons, one hole:
  formula   : (1) & (2) & (-1 | -2)
  result    : UNSAT

solveWith on the same formula:
  no assumptions : SAT [x1=true, x2=true, x3=true, x4=true]
      2 decisions, 2 propagations, 0 conflicts
  assuming -1    : SAT [x1=false, x2=true, x3=true, x4=true]
      0 decisions, 3 propagations, 0 conflicts
  assuming -4    : UNSAT
      0 decisions, 3 propagations, 1 conflicts
  models        : 2
      [x1=true, x2=true, x3=true, x4=true]
      [x1=false, x2=true, x3=true, x4=true]
  onto x1, x2   : [x1=true, x2=true] [x1=false, x2=true]

Strict DIMACS:
  p cnf 3 2\n1 -3 0\n2 0\n
      -> 3 variables, 2 clauses
  p cnf 3 2\n1 -3 0\n
      -> Dimacs: line 2: p line declares 2 clauses, found 1
  p cnf 2 1\n1 -3 0\n
      -> Dimacs: line 2: literal -3 exceeds the declared 2 variables
  p cnf 2 1\n1 ~2 0\n
      -> Dimacs: line 2: not an integer literal in range: ~2
  solver output for the formula above:
      s SATISFIABLE
      v 1 2 3 4 0

Tseitin: (x1 xor x2) -> (x3 & not x1)
  encode   : root 6, 10 clauses: (-4 | 1 | 2) & (-4 | -1 | -2) & (4 | -1 | 2) & (4 | 1 | -2) & (-5 | 3) & (-5 | -1) & (5 | -3 | 1) & (-6 | -4 | 5) & (6 | 4) & (6 | -5)
  encodePG : root 6, 5 clauses
  models of the formula over x1..x3: 5 of 8

Cardinality: exactly 2 of x1..x4
  27 clauses, 7 new variables
  1 2 -3 -4
  1 -2 3 -4
  1 -2 -3 4
  -1 2 3 -4
  -1 2 -3 4
  -1 -2 3 4

Eight queens (exactlyOne per row, atMostOne per column and diagonal):
  . . Q . . . . .
  . . . . . Q . .
  . Q . . . . . .
  . . . . Q . . .
  . . . . . . . Q
  Q . . . . . . .
  . . . . . . Q .
  . . . Q . . . .
  201 decisions, 13646 propagations, 177 conflicts
  solutions for n = 4, 5, 6: 2, 10, 4
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-sat
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-sat/sat.mlb` from your own `.mlb`
(MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                   smlpkg manifest
Makefile                                  MLton + Poly/ML targets
.github/workflows/ci.yml                  CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-sat/
  sat.sig    SAT signature (with the nested Tseitin and Card signatures)
  sat.sml    DPLL + DIMACS, then the array engine, enumeration,
             strict DIMACS, Tseitin and Card
  sources.mlb / sat.mlb
examples/
  demo.sml   DIMACS parse + solve + verify walkthrough, then assumptions,
             enumeration, strict DIMACS, Tseitin, cardinality, eight queens
test/
  harness.sml / test.sml                  the original 61 reference checks
  more.sml                                277 checks for the later additions
  entry.sml / main.sml
tools/polybuild                           Poly/ML build wrapper
```

## Tests

338 deterministic checks.

The first 61 (`test/test.sml`): trivial SAT/UNSAT, the contradiction
`{x} & {~x}`, the pigeonhole instance `PHP(2,1)`, the full set of eight
3-variable clauses (UNSAT) with one 7-clause subset (SAT), several satisfiable
3-SAT formulas whose returned models are re-checked with `verify`,
unit-propagation and pure-literal paths, model completeness over `numVars`,
`verify` rejecting wrong/partial models, and DIMACS parsing (comments,
multi-line clauses, trailing `%`, empty clauses, bad-token errors, and
out-of-range literals that raise `Dimacs` rather than `Overflow`) with a
`toDimacs`/`parseDimacs` round trip.

The other 277 (`test/more.sml`) compare against a truth-table oracle written
in the test file, closed forms, or values worked out by hand; most checks loop
over many generated instances and report one line:

- gaps in the first suite: all eight 7-clause subsets, `toDimacs []` and
  `[[]]`, CR LF input, a last clause without `0`, repeated literals,
  tautologies, a repeated variable in an assignment;
- a generated corpus: 100 random 3-SAT instances at clause/variable ratio 4.26
  for 3 to 12 variables, six with 20 variables and 91 clauses, and pigeonhole
  `PHP(n+1,n)` up to n = 6 (n = 5 for `solve`), checked for `solve` and for
  `solveWith` under each branching rule;
- `solveWith` on 600 mixed formulas (empty clauses, repeats, tautologies),
  with and without assumptions; statistics and the decision budget on small
  formulas followed by hand; counters that stop at 2^31-1, and the budget on
  a full counter; one formula on which the four branching rules
  reach four different, hand-derived models; sparse variable numbers;
  `Malformed` on literal 0 and `Int.minInt`;
- `allModels`, `countModels`, `foldModels` and `projectedModels` against the
  truth table on 500 formulas, and `3^n` models for n disjoint 2-clauses;
- strict DIMACS: every rejection with its line number, exact output text,
  round trips; solver-output text both ways;
- Tseitin: 250 random formulas over 6 inputs, each encoding checked on all 64
  rows and by model count;
- Card: every encoding on 0 to 8 inputs for every k from -1 to 10 against
  binomial sums, uniqueness of the extension where it is claimed, negative and
  repeated literals;
- scale: 20,000 variables or clauses through the engine, the enumeration
  functions, the DIMACS and result text, a formula nested 20,000 deep, and
  the linear-size cardinality encodings.

The instances are generated in the test file by a linear congruential
generator; no benchmark files are included. Run `make all-tests` to verify
identical output under both compilers. The suite peaks at roughly 200 MB of
memory under either compiler.

## License

MIT. See [LICENSE](LICENSE).
