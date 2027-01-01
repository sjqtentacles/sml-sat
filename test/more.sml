(* Tests for the later additions to sml-sat (array engine, enumeration,
   strict DIMACS, Tseitin, cardinality encodings) and for gaps in the
   original suite.  Every expectation here comes from a truth-table oracle
   written in this file, from a closed form (binomial sums, powers of two),
   or from a value worked out by hand; none is read back from the library.

   All formulas are generated here: a linear congruential generator with the
   constants of Numerical Recipes (a = 1664525, c = 1013904223, modulus 2^32)
   supplies the "random" instances, so runs are identical everywhere. *)

structure MoreTests =
struct
  open Harness
  structure S = Sat
  structure T = Sat.Tseitin
  structure C = Sat.Card

  (* ---------------- deterministic generator ---------------- *)
  val seed = ref (0w1 : Word32.word)
  fun reseed k = seed := Word32.fromInt k
  fun rnd n =
    (seed := !seed * 0w1664525 + 0w1013904223;
     Word32.toInt (Word32.>> (!seed, 0w8)) mod n)

  (* ---------------- truth-table oracle ---------------- *)
  (* bit v-1 of `mask` is the value of variable v *)
  fun bit (mask, v) = Word.andb (Word.>> (mask, Word.fromInt (v - 1)), 0w1) = 0w1
  fun litTrue mask l = if l > 0 then bit (mask, l) else not (bit (mask, ~l))
  fun holds cnf mask = List.all (List.exists (litTrue mask)) cnf
  fun pow2 n = Word.<< (0w1, Word.fromInt n)
  (* masks over variables 1..n that satisfy cnf, ascending *)
  fun bruteModels n cnf =
    let
      val top = pow2 n
      fun go (m, acc) =
        if m = top then List.rev acc
        else go (m + 0w1, if holds cnf m then m :: acc else acc)
    in go (0w0, []) end
  fun maskOf (m : S.assignment) =
    List.foldl (fn ((v, b), w) => if b then Word.orb (w, pow2 (v - 1)) else w) 0w0 m
  fun popcount (w : word) =
    let fun go (w, n) = if w = 0w0 then n else go (Word.>> (w, 0w1), n + Word.toInt (Word.andb (w, 0w1)))
    in go (w, 0) end

  (* sorted distinct list, by insertion: only for short lists *)
  fun insertW (x : word, []) = [x]
    | insertW (x, y :: ys) =
        if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertW (x, ys)
  fun sortW xs = List.foldl insertW [] xs
  fun insertI (x : int, []) = [x]
    | insertI (x, y :: ys) =
        if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertI (x, ys)
  fun varsOf cnf = List.foldl (fn (c, a) => List.foldl (fn (l, a) => insertI (abs l, a)) a c) [] cnf

  (* ---------------- formula generators ---------------- *)
  (* m clauses of three distinct variables out of 1..n, random signs *)
  fun rand3sat (n, m) =
    List.tabulate (m, fn _ =>
      let
        val a = rnd n + 1
        fun other used = let val x = rnd n + 1 in if List.exists (fn y => y = x) used then other used else x end
        val b = other [a]
        val c = other [a, b]
        fun sg v = if rnd 2 = 0 then v else ~v
      in [sg a, sg b, sg c] end)

  (* clauses of length 0..4 over 1..n, repeats and tautologies allowed *)
  fun randMixed n =
    List.tabulate (rnd 9, fn _ =>
      List.tabulate (if rnd 12 = 0 then 0 else 1 + rnd 4, fn _ =>
        let val v = rnd n + 1 in if rnd 2 = 0 then v else ~v end))

  (* pigeonhole: p pigeons into h holes; variable (i-1)*h + j = pigeon i in hole j *)
  fun php (p, h) =
    let
      fun v (i, j) = (i - 1) * h + j
      val each = List.tabulate (p, fn i => List.tabulate (h, fn j => v (i + 1, j + 1)))
      val excl =
        List.concat (List.tabulate (h, fn j =>
          List.concat (List.tabulate (p, fn i =>
            List.tabulate (p - i - 1, fn d => [~ (v (i + 1, j + 1)), ~ (v (i + 2 + d, j + 1))])))))
    in each @ excl end

  val heuristics =
    [("FirstUnassigned", S.FirstUnassigned), ("DLIS", S.DLIS),
     ("MOMS", S.MOMS), ("JeroslowWang", S.JeroslowWang)]
  fun cfg h = {assumptions = [], maxDecisions = NONE, heuristic = h}

  fun isMalformed thunk = (ignore (thunk ()); false) handle S.Malformed _ => true | _ => false
  fun dimacsMsg thunk = (ignore (thunk ()); "no exception") handle S.Dimacs m => m | _ => "other exception"
  fun dimacsAt (n, thunk) = String.isPrefix ("line " ^ Int.toString n ^ ":") (dimacsMsg thunk)

  (* count i in 0..n-1 for which f i is false *)
  fun failures (n, f) =
    let fun go (i, k) = if i >= n then k else go (i + 1, if f i then k else k + 1)
    in go (0, 0) end
  fun allOk name (n, f) = checkInt name (0, failures (n, f))

  fun binom (n, k) =
    if k < 0 orelse k > n then 0
    else let fun go (i, acc) = if i > k then acc else go (i + 1, acc * (n - i + 1) div i) in go (1, 1) end

  (* ================================================================ *)
  fun oldApiGaps () =
    let
      val () = section "original API: gaps in the first suite"
      val () = check "a bad token raises Dimacs, not another exception"
                 ((ignore (S.parseDimacs "p cnf 1 1\n1 x 0\n"); false)
                  handle S.Dimacs _ => true | _ => false)
      val () = checkString "toDimacs []" ("p cnf 0 0\n", S.toDimacs [])
      val () = checkString "toDimacs [[]]" ("p cnf 0 1\n 0\n", S.toDimacs [[]])
      val () = check "CR LF line ends" (S.parseDimacs "p cnf 2 2\r\n1 -2 0\r\n2 0\r\n" = [[1, ~2], [2]])
      val () = check "final clause without 0 is kept" (S.parseDimacs "1 2 0\n-1 3" = [[1, 2], [~1, 3]])
      val () = check "duplicate literals [[1,1]]" (S.solve [[1, 1]] = SOME [(1, true)])
      val () = check "tautology [[1,~1]] is SAT with a verifying model"
                 (case S.solve [[1, ~1]] of SOME m => S.verify [[1, ~1]] m | NONE => false)
      val () = checkBool "verify reads the first entry of a repeated variable (true first)"
                 (true, S.verify [[1]] [(1, true), (1, false)])
      val () = checkBool "verify reads the first entry of a repeated variable (false first)"
                 (false, S.verify [[1]] [(1, false), (1, true)])
      val () = checkInt "numVars is the largest magnitude, not a count" (5, S.numVars [[5]])
      val all8 =
        [[ 1,  2,  3], [ 1,  2, ~3], [ 1, ~2,  3], [ 1, ~2, ~3],
         [~1,  2,  3], [~1,  2, ~3], [~1, ~2,  3], [~1, ~2, ~3]]
      fun without i = List.filter (fn c => c <> List.nth (all8, i)) all8
      val () = allOk "each of the eight 7-clause subsets is SAT with a verifying model"
                 (8, fn i => let val f = without i
                             in List.length f = 7 andalso S.isSat f
                                andalso (case S.solve f of SOME m => S.verify f m | NONE => false)
                             end)
    in () end

  (* ================================================================ *)
  fun corpus () =
    let
      val () = section "corpus: random 3-SAT at ratio 4.26 against a truth table"
      (* 10 instances for each n = 3..12 *)
      val () = reseed 2024
      val insts =
        List.concat (List.tabulate (10, fn k =>
          let val n = k + 3
              val m = (426 * n + 50) div 100
          in List.tabulate (10, fn _ => (n, rand3sat (n, m))) end))
      val nSat = List.length (List.filter (fn (n, f) => not (List.null (bruteModels n f))) insts)
      val () = check "the corpus has both satisfiable and unsatisfiable instances"
                 (nSat >= 20 andalso nSat <= 80)
      val () = checkInt "solve agrees with the truth table, models verify" (0,
                 List.length (List.filter (fn (n, f) =>
                   let val sat = not (List.null (bruteModels n f))
                   in not (S.isSat f = sat
                           andalso (case S.solve f of
                                      NONE => not sat
                                    | SOME m => sat andalso S.verify f m andalso holds f (maskOf m)))
                   end) insts))
      val () = List.app (fn (hn, h) =>
                 checkInt ("solveWith " ^ hn ^ " agrees, models verify") (0,
                   List.length (List.filter (fn (n, f) =>
                     let val sat = not (List.null (bruteModels n f))
                     in not (case #1 (S.solveWith (cfg h) f) of
                               S.SAT m => sat andalso S.verify f m andalso holds f (maskOf m)
                             | S.UNSAT => not sat
                             | S.UNKNOWN => false)
                     end) insts)))
                 heuristics
      val () = checkInt "parseDimacs (toDimacs f) = f on the corpus" (0,
                 List.length (List.filter (fn (_, f) => S.parseDimacs (S.toDimacs f) <> f) insts))
      val () = checkInt "countModels = truth-table count" (0,
                 List.length (List.filter (fn (n, f) =>
                   let val occ = List.length (varsOf f)
                       val cnt = List.length (bruteModels n f) div Word.toInt (pow2 (n - occ))
                   in S.countModels f <> IntInf.fromInt cnt end) insts))

      val () = section "corpus: 20 variables, 91 clauses (generated here)"
      val () = reseed 91
      val big = List.tabulate (6, fn _ => rand3sat (20, 91))
      val () = checkInt "solve and solveWith agree with the truth table" (0,
                 List.length (List.filter (fn f =>
                   let val sat = not (List.null (bruteModels 20 f))
                       fun good (S.SAT m) = sat andalso S.verify f m
                         | good S.UNSAT = not sat
                         | good S.UNKNOWN = false
                   in not ((case S.solve f of SOME m => sat andalso S.verify f m | NONE => not sat)
                           andalso List.all (fn (_, h) => good (#1 (S.solveWith (cfg h) f))) heuristics)
                   end) big))

      val () = section "corpus: pigeonhole PHP(n+1, n) is UNSAT"
      val () = allOk "solve, n = 2..5" (4, fn i => S.solve (php (i + 3, i + 2)) = NONE)
      val () = List.app (fn (hn, h) =>
                 allOk ("solveWith " ^ hn ^ ", n = 2..6")
                   (5, fn i => #1 (S.solveWith (cfg h) (php (i + 3, i + 2))) = S.UNSAT))
                 heuristics
      val () = allOk "PHP(n, n) is SAT and the model verifies, n = 1..6"
                 (6, fn i => let val f = php (i + 1, i + 1)
                             in case #1 (S.solveWith (cfg S.JeroslowWang) f) of
                                  S.SAT m => S.verify f m | _ => false
                             end)
      val () = checkBool "PHP(5,4) has no model to count" (true, S.countModels (php (5, 4)) = 0)
      val () = checkBool "PHP(4,4) has 4! models" (true, S.countModels (php (4, 4)) = 24)
    in () end

  (* ================================================================ *)
  fun engine () =
    let
      val () = section "solveWith: mixed random formulas against a truth table"
      (* formulas over 1..6 with empty clauses, repeats and tautologies *)
      val () = reseed 7
      val mixed = List.tabulate (600, fn _ => randMixed 6)
      fun okModel f m = S.verify f m andalso List.map #1 m = varsOf f
      val () = List.app (fn (hn, h) =>
                 checkInt (hn ^ ": result, model and model's variable list") (0,
                   List.length (List.filter (fn f =>
                     let val sat = not (List.null (bruteModels 6 f))
                     in not (case #1 (S.solveWith (cfg h) f) of
                               S.SAT m => sat andalso okModel f m
                             | S.UNSAT => not sat
                             | S.UNKNOWN => false)
                     end) mixed)))
                 heuristics

      val () = section "solveWith: assumptions"
      (* one to three assumption literals over 1..7 (7 never occurs) *)
      val () = reseed 11
      val withAs =
        List.map (fn f => (f, List.tabulate (1 + rnd 3, fn _ =>
                                let val v = rnd 7 + 1 in if rnd 2 = 0 then v else ~v end)))
                 mixed
      val () = List.app (fn (hn, h) =>
                 checkInt (hn ^ ": agrees with the truth table under assumptions") (0,
                   List.length (List.filter (fn (f, asm) =>
                     let
                       val g = f @ List.map (fn a => [a]) asm
                       val sat = not (List.null (bruteModels 7 g))
                     in not (case #1 (S.solveWith {assumptions = asm, maxDecisions = NONE, heuristic = h} f) of
                               S.SAT m => sat andalso S.verify g m
                                          andalso List.map #1 m = varsOf g
                             | S.UNSAT => not sat
                             | S.UNKNOWN => false)
                     end) withAs)))
                 heuristics
      val () = check "an assumption the formula refutes gives UNSAT"
                 (#1 (S.solveWith {assumptions = [~1], maxDecisions = NONE, heuristic = S.DLIS} [[1, 2], [1, ~2]]) = S.UNSAT)
      val () = check "the same formula without it is SAT"
                 (#1 (S.solveWith (cfg S.DLIS) [[1, 2], [1, ~2]]) = S.SAT [(1, true), (2, true)])
      (* x1 is forced, but only a search shows it: under -1 the four clauses
         are all the 2-clauses over x2, x3.  By hand: one decision, two
         conflicts, and the assumption must not be flipped to escape. *)
      val forced = [[1, 2, 3], [1, 2, ~3], [1, ~2, 3], [1, ~2, ~3]]
      val () = check "an assumption refuted only by search gives UNSAT, not a model with it flipped"
                 (S.solveWith {assumptions = [~1], maxDecisions = NONE, heuristic = S.FirstUnassigned} forced
                  = (S.UNSAT, {decisions = 1, propagations = 2, conflicts = 2})
                  andalso List.all (fn (_, h) => #1 (S.solveWith {assumptions = [~1], maxDecisions = NONE, heuristic = h} forced) = S.UNSAT) heuristics
                  andalso List.all (fn (_, h) => (case #1 (S.solveWith (cfg h) forced) of S.SAT m => S.verify forced m | _ => false)) heuristics)
      val () = reseed 17
      val hardAs = List.tabulate (60, fn _ =>
                     (rand3sat (10, 40), List.tabulate (2, fn _ => let val v = rnd 10 + 1 in if rnd 2 = 0 then v else ~v end)))
      val () = List.app (fn (hn, h) =>
                 checkInt (hn ^ ": 3-SAT near the threshold under two assumptions") (0,
                   List.length (List.filter (fn (f, asm) =>
                     let val g = f @ List.map (fn a => [a]) asm
                         val sat = not (List.null (bruteModels 10 g))
                     in not (case #1 (S.solveWith {assumptions = asm, maxDecisions = NONE, heuristic = h} f) of
                               S.SAT m => sat andalso S.verify g m
                             | S.UNSAT => not sat
                             | S.UNKNOWN => false)
                     end) hardAs)))
                 heuristics
      val () = check "contradictory assumptions give UNSAT"
                 (#1 (S.solveWith {assumptions = [3, ~3], maxDecisions = NONE, heuristic = S.MOMS} [[1, 2]]) = S.UNSAT)
      val () = check "an assumption is not overridden by a pure literal"
                 (#1 (S.solveWith {assumptions = [~1], maxDecisions = NONE, heuristic = S.FirstUnassigned} [[1, 2]])
                  = S.SAT [(1, false), (2, true)])
      val () = check "an assumption on a variable outside the formula appears in the model"
                 (#1 (S.solveWith {assumptions = [~9], maxDecisions = NONE, heuristic = S.JeroslowWang} [[1]])
                  = S.SAT [(1, true), (9, false)])
      val () = check "assumptions on the empty formula"
                 (#1 (S.solveWith {assumptions = [2, ~1], maxDecisions = NONE, heuristic = S.FirstUnassigned} [])
                  = S.SAT [(1, false), (2, true)])

      val () = section "solveWith: statistics and the decision budget"
      val sq = [[1, 2], [~1, 2], [1, ~2], [~1, ~2]]
      (* by hand: decide 1; 2 follows; conflict; flip to ~1; 2 follows; conflict *)
      val () = check "all four 2-clauses: UNSAT with 1 decision, 2 propagations, 2 conflicts"
                 (S.solveWith (cfg S.FirstUnassigned) sq
                  = (S.UNSAT, {decisions = 1, propagations = 2, conflicts = 2}))
      val () = check "the same needs a decision: budget 0 gives UNKNOWN"
                 (S.solveWith {assumptions = [], maxDecisions = SOME 0, heuristic = S.FirstUnassigned} sq
                  = (S.UNKNOWN, {decisions = 0, propagations = 0, conflicts = 0}))
      val () = check "a negative budget counts as 0"
                 (#1 (S.solveWith {assumptions = [], maxDecisions = SOME ~5, heuristic = S.FirstUnassigned} sq) = S.UNKNOWN)
      val () = check "budget 1 is enough"
                 (#1 (S.solveWith {assumptions = [], maxDecisions = SOME 1, heuristic = S.FirstUnassigned} sq) = S.UNSAT)
      val chain4 = [[1], [~1, 2], [~2, 3], [~3, 4]]
      (* by hand: the unit gives 1; 4 occurs only positively and is set as a
         pure literal (not a propagation); 2 and 3 follow by propagation *)
      val () = check "a unit chain: SAT without a decision, even with budget 0"
                 (S.solveWith {assumptions = [], maxDecisions = SOME 0, heuristic = S.MOMS} chain4
                  = (S.SAT [(1, true), (2, true), (3, true), (4, true)],
                     {decisions = 0, propagations = 3, conflicts = 0}))
      val () = check "the same chain closed into a loop has no pure literal: 4 propagations"
                 (S.solveWith {assumptions = [], maxDecisions = SOME 0, heuristic = S.MOMS} ([~4, 1] :: chain4)
                  = (S.SAT [(1, true), (2, true), (3, true), (4, true)],
                     {decisions = 0, propagations = 4, conflicts = 0}))
      val () = check "pure literals are set at the root without a decision"
                 (S.solveWith {assumptions = [], maxDecisions = SOME 0, heuristic = S.FirstUnassigned} [[1, ~2], [1, 3], [~2, 3]]
                  = (S.SAT [(1, true), (2, false), (3, true)],
                     {decisions = 0, propagations = 0, conflicts = 0}))
      (* by hand: [1,1] is the unit 1; [-1,-1,2] is [-1,2] and gives 2 *)
      val () = check "repeated literals are merged: [1,1] acts as a unit clause"
                 (S.solveWith {assumptions = [], maxDecisions = SOME 0, heuristic = S.FirstUnassigned} [[1, 1], [~1, ~1, 2], [~2, 1]]
                  = (S.SAT [(1, true), (2, true)], {decisions = 0, propagations = 2, conflicts = 0}))
      val () = check "a root conflict between unit clauses is counted"
                 (S.solveWith (cfg S.FirstUnassigned) [[1], [~1]]
                  = (S.UNSAT, {decisions = 0, propagations = 1, conflicts = 1}))
      (* the budget is a pure cut-off: under it the answer is UNKNOWN exactly
         when the unlimited run needs more decisions *)
      val () = reseed 33
      val hard = List.tabulate (40, fn _ => rand3sat (10, 43))
      val () = List.app (fn (hn, h) =>
                 checkInt (hn ^ ": budget k gives UNKNOWN exactly when more than k decisions are needed") (0,
                   List.length (List.filter (fn f =>
                     let
                       val (r, {decisions = d, ...}) = S.solveWith (cfg h) f
                       fun at k = #1 (S.solveWith {assumptions = [], maxDecisions = SOME k, heuristic = h} f)
                     in not (at d = r andalso (d = 0 orelse at (d - 1) = S.UNKNOWN)
                             andalso at (d + 3) = r)
                     end) hard)))
                 heuristics
      val () = check "the hard instances do need decisions"
                 (List.exists (fn f => #decisions (#2 (S.solveWith (cfg S.FirstUnassigned) f)) >= 3) hard)

      val () = section "solveFrom: running totals, and counters that stop at 2^31-1"
      val top = 2147483647
      fun from (d, p, c) lim h =
        S.solveFrom {decisions = d, propagations = p, conflicts = c}
                    {assumptions = [], maxDecisions = lim, heuristic = h}
      (* one plain run per instance and rule gives the increments; the run
         started at (d, p, c) must report min (start + increment, 2^31-1) *)
      fun plus (a, b) = if a > top - b then top else a + b
      fun shifted (d, p, c) h f =
        let
          val (r, {decisions, propagations, conflicts}) = S.solveWith (cfg h) f
        in
          from (d, p, c) NONE h f
          = (r, {decisions = plus (d, decisions), propagations = plus (p, propagations),
                 conflicts = plus (c, conflicts)})
        end
      val () = List.app (fn (hn, h) =>
                 check (hn ^ ": starting values are added, and no counter passes 2^31-1")
                   (List.all (fn f =>
                      List.all (fn st => shifted st h f)
                        [(0, 0, 0), (5, 70, 900), (top, top, top), (top - 1, 0, 0),
                         (0, top - 1, 0), (0, 0, top - 1), (top - 2, top - 3, top - 1)])
                      hard))
                 heuristics
      (* every place that counts: a root unit, a root conflict, a conflict
         while propagating at the root and one under an assumption *)
      val full = {decisions = top, propagations = top, conflicts = top}
      val () = check "all counters full: each way to UNSAT leaves them at 2^31-1"
                 (List.all (fn (asm, f) =>
                    S.solveFrom full {assumptions = asm, maxDecisions = NONE, heuristic = S.FirstUnassigned} f
                    = (S.UNSAT, full))
                    [([], sq), ([], [[1], [~1]]), ([], [[1], [~1, 2], [~1, ~2]]),
                     ([1], [[~1, 2], [~1, ~2], [1, 3], [1, ~3]])])
      (* sq needs exactly one decision *)
      val () = check "the budget still works on a full or nearly full counter"
                 (#1 (from (top, 0, 0) (SOME top) S.FirstUnassigned sq) = S.UNKNOWN
                  andalso #1 (from (top, 0, 0) (SOME 0) S.FirstUnassigned sq) = S.UNKNOWN
                  andalso #1 (from (top - 1, 0, 0) (SOME top) S.FirstUnassigned sq) = S.UNSAT
                  andalso #1 (from (top - 1, 0, 0) (SOME (top - 1)) S.FirstUnassigned sq) = S.UNKNOWN
                  andalso #1 (from (top, 0, 0) NONE S.FirstUnassigned sq) = S.UNSAT)
      val maxInt = ref (Option.getOpt (Int.maxInt, top))
      val () = check "a budget or starting value of Int.maxInt is read as 2^31-1"
                 (#1 (from (top, 0, 0) (SOME (!maxInt)) S.FirstUnassigned sq) = S.UNKNOWN
                  andalso from (!maxInt, !maxInt, !maxInt) NONE S.FirstUnassigned sq = (S.UNSAT, full)
                  andalso from (!maxInt, !maxInt, !maxInt) NONE S.FirstUnassigned [[]] = (S.UNSAT, full))
      val () = check "a budget shared by two calls: 1 decision is used up by the first"
                 (let val (r, st) = from (0, 0, 0) (SOME 1) S.FirstUnassigned sq
                  in r = S.UNSAT
                     andalso #1 (S.solveFrom st {assumptions = [], maxDecisions = SOME 1, heuristic = S.FirstUnassigned} sq) = S.UNKNOWN
                     andalso #1 (S.solveFrom st {assumptions = [], maxDecisions = SOME 2, heuristic = S.FirstUnassigned} sq) = S.UNSAT
                  end)
      val () = check "a negative starting value raises Malformed"
                 (isMalformed (fn () => from (~1, 0, 0) NONE S.DLIS sq)
                  andalso isMalformed (fn () => from (0, ~1, 0) NONE S.DLIS sq)
                  andalso isMalformed (fn () => from (0, 0, ~1) NONE S.DLIS sq))

      val () = section "solveWith: each branching rule makes its own choices"
      (* A formula on which the four rules, followed by hand, reach four
         different models.  7 and 8 are pure and set at the root; that
         satisfies the last three clauses, which JeroslowWang's static
         scores still count and the dynamic rules no longer see. *)
      val q = [[1, 2], [~1, ~2], [1, 5], [~5, ~1],
               [2, 3, 4, 6], [2, ~3, ~4, 6], [2, 3, ~4, ~6],
               [1, ~3, 7], [1, ~3, 8], [1, ~3, 7, 8]]
      fun bits h =
        case #1 (S.solveWith (cfg h) q) of
          S.SAT m => String.implode (List.map (fn (_, b) => if b then #"T" else #"F") m)
        | _ => "no model"
      (* 1 first, true; then the lowest free variable each time *)
      val () = checkString "FirstUnassigned" ("TFTTFTTT", bits S.FirstUnassigned)
      (* literal 2 is in four unsatisfied clauses, more than any other *)
      val () = checkString "DLIS" ("FTTTTTTT", bits S.DLIS)
      (* 1 leads in the 2-clauses; then 3 (true) among the 3-clauses left; then -4 *)
      val () = checkString "MOMS" ("TFTFFTTT", bits S.MOMS)
      (* scores in units of 2^60: x1 21, x2 11, x3 8 with -3 (6) ahead of 3 (2) *)
      val () = checkString "JeroslowWang" ("TFFFFTTT", bits S.JeroslowWang)
      val () = check "decisions made: 3, 4, 4 and 3"
                 (List.map (fn (_, h) => #decisions (#2 (S.solveWith (cfg h) q))) heuristics = [3, 4, 4, 3])

      val () = section "solveWith: sparse numbering, malformed input"
      val big = 2147483647
      val () = check "[[2147483647, -5], [5]] is solved without a table of 2^31 entries"
                 (#1 (S.solveWith (cfg S.JeroslowWang) [[big, ~5], [5]]) = S.SAT [(5, true), (big, true)])
      val () = check "[[-2147483647]]"
                 (#1 (S.solveWith (cfg S.DLIS) [[~big]]) = S.SAT [(big, false)])
      fun spread v = if v > 0 then 1000003 * v + 7 else ~(1000003 * (~v) + 7)
      val () = List.app (fn (hn, h) =>
                 checkInt (hn ^ ": renumbering the variables sparsely changes nothing") (0,
                   List.length (List.filter (fn f =>
                     let val g = List.map (List.map spread) f
                     in not (case (#1 (S.solveWith (cfg h) f), #1 (S.solveWith (cfg h) g)) of
                               (S.SAT m, S.SAT m') => List.map (fn (v, b) => (spread v, b)) m = m'
                             | (S.UNSAT, S.UNSAT) => true
                             | _ => false)
                     end) (List.take (mixed, 200)))))
                 heuristics
      val () = check "literal 0 in a clause raises Malformed"
                 (isMalformed (fn () => S.solveWith (cfg S.FirstUnassigned) [[1], [2, 0]]))
      val () = check "literal 0 as an assumption raises Malformed"
                 (isMalformed (fn () => S.solveWith {assumptions = [0], maxDecisions = NONE, heuristic = S.DLIS} [[1]]))
      val minInt = ref (valOf Int.minInt)
      val () = check "Int.minInt as a literal raises Malformed (no Overflow)"
                 (isMalformed (fn () => S.solveWith (cfg S.MOMS) [[!minInt]])
                  andalso isMalformed (fn () => S.solveWith {assumptions = [!minInt], maxDecisions = NONE, heuristic = S.MOMS} [])
                  andalso isMalformed (fn () => S.countModels [[1, !minInt]])
                  andalso isMalformed (fn () => S.allModels [[0]])
                  andalso isMalformed (fn () => S.variables [[!minInt]])
                  andalso isMalformed (fn () => S.fromLits [!minInt])
                  andalso isMalformed (fn () => S.satisfies [[!minInt]] [(1, true)])
                  andalso isMalformed (fn () => S.toDimacsWith {numVars = 5} [[!minInt]]))
      val () = checkBool "wellFormed accepts ordinary formulas" (true, S.wellFormed [[1, ~2], [], [big]])
      val () = checkBool "wellFormed rejects a literal 0" (false, S.wellFormed [[1], [2, 0]])
      val () = checkBool "wellFormed rejects Int.minInt" (false, S.wellFormed [[!minInt]])
      val () = checkIntList "variables: distinct, ascending" ([2, 5, 9], S.variables [[~9, 2], [5, ~2, 9], []])
      val () = checkIntList "variables []" ([], S.variables [[]])
      val () = check "empty formula: SAT []" (S.solveWith (cfg S.DLIS) [] = (S.SAT [], {decisions = 0, propagations = 0, conflicts = 0}))
      val () = check "empty clause: UNSAT" (#1 (S.solveWith (cfg S.MOMS) [[1], []]) = S.UNSAT)
      val () = check "a tautology-only variable still gets a value"
                 (#1 (S.solveWith (cfg S.FirstUnassigned) [[4, ~4], [2]]) = S.SAT [(2, true), (4, true)])

      val () = section "satisfies = verify"
      (* random assignments over 0..8 with repeats and gaps, against the
         truth-table definition and against verify; literal 0 included *)
      val () = reseed 44
      val () = allOk "3000 random formula / assignment pairs"
                 (3000, fn _ =>
                    let
                      val f = List.tabulate (rnd 6, fn _ => List.tabulate (rnd 4, fn _ => rnd 17 - 8))
                      val a = List.tabulate (rnd 10, fn _ => (rnd 9, rnd 2 = 0))
                      fun look v = case List.find (fn (w, _) => w = v) a of SOME (_, b) => SOME b | NONE => NONE
                      val expect = List.all (List.exists (fn l => look (abs l) = SOME (l > 0))) f
                    in S.satisfies f a = expect andalso S.verify f a = expect end)
      val () = check "the first entry of a repeated variable is read"
                 (S.satisfies [[1]] [(1, true), (1, false)] andalso not (S.satisfies [[1]] [(1, false), (1, true)]))
      val () = check "satisfies on empty inputs" (S.satisfies [] [] andalso not (S.satisfies [[]] [(1, true)]) andalso not (S.satisfies [[1]] []))

      val () = section "solveN"
      val () = check "pads to 1..n, unused variables true"
                 (S.solveN 5 [[~2], [4, 2]] = SOME [(1, true), (2, false), (3, true), (4, true), (5, true)])
      val () = check "solveN 0 []" (S.solveN 0 [] = SOME [])
      val () = check "solveN 3 []" (S.solveN 3 [] = SOME [(1, true), (2, true), (3, true)])
      val () = check "UNSAT gives NONE" (S.solveN 2 [[1], [~1]] = NONE)
      val () = check "a variable above n raises Malformed" (isMalformed (fn () => S.solveN 2 [[1, ~3]]))
      val () = check "negative n raises Malformed" (isMalformed (fn () => S.solveN ~1 []))
      val () = checkInt "solveN (numVars f) f: same verdict as solve, complete verifying model" (0,
                 List.length (List.filter (fn f =>
                   let val n = S.numVars f
                   in not (case (S.solve f, S.solveN n f) of
                             (NONE, NONE) => true
                           | (SOME _, SOME m) => S.verify f m andalso List.map #1 m = List.tabulate (n, fn i => i + 1)
                           | _ => false)
                   end) mixed))
    in () end

  (* ================================================================ *)
  fun enumeration () =
    let
      val () = section "model enumeration against a truth table"
      val () = reseed 5
      val fs = List.tabulate (500, fn _ => randMixed 6)
      (* masks over the occurring variables only, via a truth table over 1..6
         restricted to assignments where the absent variables are false *)
      fun occModels f =
        let val occ = varsOf f
        in List.filter (fn m => List.all (fn v => List.exists (fn w => w = v) occ orelse not (bit (m, v)))
                                         [1, 2, 3, 4, 5, 6])
                       (bruteModels 6 f)
        end
      val () = checkInt "allModels: exactly the models, each once, each over the occurring variables" (0,
                 List.length (List.filter (fn f =>
                   let val ms = S.allModels f
                   in not (List.all (fn m => List.map #1 m = varsOf f) ms
                           andalso List.length ms = List.length (occModels f)
                           andalso sortW (List.map maskOf ms) = occModels f)
                   end) fs))
      val () = checkInt "countModels = number of such models" (0,
                 List.length (List.filter (fn f =>
                   S.countModels f <> IntInf.fromInt (List.length (occModels f))) fs))
      (* a fold that keeps no list: the truth table gives its value *)
      val () = checkInt "foldModels: number of models and of true values, against the truth table" (0,
                 List.length (List.filter (fn f =>
                   S.foldModels (fn (m, (k, t)) => (k + 1, t + List.length (List.filter #2 m))) (0, 0) f
                   <> (List.length (occModels f), List.foldl (fn (m, t) => popcount m + t) 0 (occModels f))) fs))
      (* projection onto a random sublist of 1..7, possibly with repeats *)
      val () = reseed 6
      val projs = List.map (fn f => (f, List.tabulate (rnd 5, fn _ => rnd 7 + 1))) fs
      fun dedup [] = [] | dedup (x :: xs) = x :: dedup (List.filter (fn y => y <> x) xs)
      val () = checkInt "projectedModels: exactly the projections of the models, each once" (0,
                 List.length (List.filter (fn (f, vs) =>
                   let
                     val vs' = dedup vs
                     fun restrict m = List.foldl (fn (v, w) => if bit (m, v) then Word.orb (w, pow2 (v - 1)) else w) 0w0 vs'
                     val expect = sortW (List.map restrict (bruteModels 7 f))
                     val got = S.projectedModels vs f
                   in not (List.all (fn m => List.map #1 m = vs') got
                           andalso List.length got = List.length expect
                           andalso sortW (List.map maskOf got) = expect)
                   end) projs))
      val () = check "allModels of x1 | x2, in search order"
                 (S.allModels [[1, 2]] = [[(1, true), (2, true)], [(1, true), (2, false)], [(1, false), (2, true)]])
      val () = check "allModels [] is the one empty model" (S.allModels [] = [[]])
      val () = check "allModels of an UNSAT formula" (S.allModels [[1], [~1]] = [])
      val () = checkBool "countModels [] = 1" (true, S.countModels [] = 1)
      val () = checkBool "countModels [[]] = 0" (true, S.countModels [[]] = 0)
      val () = checkBool "countModels counts over occurring variables: [[5]] has 1" (true, S.countModels [[5]] = 1)
      val () = checkBool "a tautology-only variable is free: [[1], [2,-2], [3,-3]] has 4" (true, S.countModels [[1], [2, ~2], [3, ~3]] = 4)
      val () = check "projectedModels keeps the order given and drops repeats"
                 (S.projectedModels [3, 1, 3] [[1], [~3, 2]] = [[(3, true), (1, true)], [(3, false), (1, true)]])
      val () = check "projection onto no variables: one empty assignment if SAT"
                 (S.projectedModels [] [[1, 2]] = [[]] andalso S.projectedModels [] [[1], [~1]] = [])
      val () = check "a projection variable outside the formula takes both values"
                 (S.projectedModels [8] [[1]] = [[(8, true)], [(8, false)]])
      val () = check "a projection variable <= 0 raises Malformed"
                 (isMalformed (fn () => S.projectedModels [1, ~2] [[1, 2]])
                  andalso isMalformed (fn () => S.projectedModels [0] [[1, 2]]))
      (* a closed form: n independent x(2i-1) | x(2i) clauses have 3^n models *)
      val () = allOk "n disjoint 2-clauses have 3^n models, n = 0..8"
                 (9, fn n => S.countModels (List.tabulate (n, fn i => [2 * i + 1, 2 * i + 2]))
                             = IntInf.pow (3, n)
                             andalso List.length (S.allModels (List.tabulate (n, fn i => [2 * i + 1, 2 * i + 2])))
                                     = IntInf.toInt (IntInf.pow (3, n)))
    in () end

  (* ================================================================ *)
  fun dimacs () =
    let
      val () = section "parseDimacsStrict"
      val ok = "c written for this test\np cnf 4 3\n1 -2 0\nc in the middle\n3\n 4 0\n-4 0\n"
      val () = check "a well-formed file"
                 (S.parseDimacsStrict ok = {numVars = 4, numClauses = 3, clauses = [[1, ~2], [3, 4], [~4]]})
      val () = check "declared but unused variables are reported"
                 (#numVars (S.parseDimacsStrict "p cnf 9 1\n1 0\n") = 9)
      val () = check "CR LF and tabs"
                 (#clauses (S.parseDimacsStrict "p cnf 2 1\r\n1\t-2 0\r\n") = [[1, ~2]])
      val () = check "an empty clause and zero clauses"
                 (#clauses (S.parseDimacsStrict "p cnf 0 1\n0\n") = [[]]
                  andalso #clauses (S.parseDimacsStrict "p cnf 3 0\n") = [])
      val () = check "a % line ends the input"
                 (#clauses (S.parseDimacsStrict "p cnf 1 2\n1 0\n-1 0\n%\n0\nrubbish\n") = [[1], [~1]])
      val () = check "the largest variable number"
                 (S.parseDimacsStrict "p cnf 2147483647 1\n-2147483647 0\n"
                  = {numVars = 2147483647, numClauses = 1, clauses = [[~2147483647]]})
      val () = check "missing p line (line of the first clause)" (dimacsAt (2, fn () => S.parseDimacsStrict "c x\n1 0\n"))
      val () = check "empty text" (dimacsAt (1, fn () => S.parseDimacsStrict ""))
      val () = check "repeated p line" (dimacsAt (3, fn () => S.parseDimacsStrict "p cnf 1 1\n1 0\np cnf 1 1\n"))
      val () = List.app (fn p => check ("malformed p line: " ^ p) (dimacsAt (1, fn () => S.parseDimacsStrict (p ^ "\n1 0\n"))))
                 ["p cnf 1", "p cnf 1 1 1", "p dnf 1 1", "p cnf -1 1", "p cnf 1 x", "pcnf 1 1", "p cnf 2147483648 1"]
      val () = check "too few clauses" (dimacsAt (2, fn () => S.parseDimacsStrict "p cnf 1 2\n1 0\n"))
      val () = check "too many clauses" (dimacsAt (3, fn () => S.parseDimacsStrict "p cnf 1 1\n1 0\n-1 0\n"))
      val () = check "a literal above V" (dimacsAt (3, fn () => S.parseDimacsStrict "p cnf 2 2\n1 0\n2 -3 0\n"))
      (* the clause count is right in both, so only the missing 0 is wrong *)
      val () = check "an unterminated last clause" (dimacsAt (3, fn () => S.parseDimacsStrict "p cnf 2 1\n1 0\n2\n"))
      val () = check "an unterminated clause before %" (dimacsAt (4, fn () => S.parseDimacsStrict "p cnf 2 1\n1 0\n2\n%\n"))
      (* two clauses are declared so that reading -0 as a terminator would
         give a well-formed file *)
      val () = List.app (fn t => check ("token " ^ t ^ " is rejected")
                                   (dimacsAt (2, fn () => S.parseDimacsStrict ("p cnf 9 2\n1 " ^ t ^ " 0\n"))))
                 ["2x", "~2", "+2", "-", "--2", "-0", "1.5", "0x5", "%", "99999999999999999999"]
      val () = check "the lenient parser still reads what the strict one rejects"
                 (S.parseDimacs "p cnf 9 1\n1 ~2 0\n" = [[1, ~2]])

      val () = section "toDimacsWith"
      val () = checkString "exact text" ("p cnf 7 2\n1 -2 0\n-7 0\n", S.toDimacsWith {numVars = 7} [[1, ~2], [~7]])
      val () = checkString "no clauses" ("p cnf 3 0\n", S.toDimacsWith {numVars = 3} [])
      val () = checkString "an empty clause" ("p cnf 0 1\n0\n", S.toDimacsWith {numVars = 0} [[]])
      val () = check "a variable above numVars raises Malformed" (isMalformed (fn () => S.toDimacsWith {numVars = 2} [[1, ~3]]))
      val () = check "literal 0 raises Malformed" (isMalformed (fn () => S.toDimacsWith {numVars = 2} [[1, 0]]))
      val () = check "negative numVars raises Malformed" (isMalformed (fn () => S.toDimacsWith {numVars = ~1} []))
      val () = reseed 12
      val () = allOk "parseDimacsStrict (toDimacsWith {numVars = 9} f) gives back 9, the count and f"
                 (300, fn _ => let val f = randMixed 6
                               in S.parseDimacsStrict (S.toDimacsWith {numVars = 9} f)
                                  = {numVars = 9, numClauses = List.length f, clauses = f}
                               end)

      val () = section "solver output text"
      val () = checkString "UNSAT" ("s UNSATISFIABLE\n", S.showResult NONE)
      val () = checkString "a model" ("s SATISFIABLE\nv 1 -2 3 0\n", S.showResult (SOME [(1, true), (2, false), (3, true)]))
      val () = checkString "the empty model" ("s SATISFIABLE\nv 0\n", S.showResult (SOME []))
      val long = S.showResult (SOME (List.tabulate (60, fn i => (i + 1, i mod 3 = 0))))
      val longLines = String.fields (fn c => c = #"\n") long
      val () = check "long models wrap: several v lines, none over 78 characters"
                 (List.length longLines > 4 andalso List.all (fn l => String.size l <= 78) longLines
                  andalso List.all (fn l => l = "" orelse String.isPrefix "v " l orelse String.isPrefix "s " l) longLines)
      val () = check "the wrapped text reads back"
                 (S.parseResult long = SOME (List.tabulate (60, fn i => (i + 1, i mod 3 = 0))))
      val () = check "parse UNSAT, with comments" (S.parseResult "c hello\ns UNSATISFIABLE\n" = NONE)
      val () = check "parse SAT; v before s; order kept"
                 (S.parseResult "v 3 -1\ns SATISFIABLE\nv 2 0\n" = SOME [(3, true), (1, false), (2, true)])
      val () = check "SAT without v lines" (S.parseResult "s SATISFIABLE\n" = SOME [])
      val () = check "toLits / fromLits"
                 (S.toLits [(3, true), (1, false)] = [3, ~1] andalso S.fromLits [3, ~1] = [(3, true), (1, false)])
      val () = check "toLits rejects a variable <= 0"
                 (isMalformed (fn () => S.toLits [(0, true)]) andalso isMalformed (fn () => S.toLits [(~2, false)])
                  andalso isMalformed (fn () => S.showResult (SOME [(0, true)])))
      val () = check "fromLits rejects 0" (isMalformed (fn () => S.fromLits [1, 0]))
      val () = List.app (fn (name, n, txt) => check ("rejected: " ^ name) (dimacsAt (n, fn () => S.parseResult txt)))
                 [("no s line", 1, "v 1 0\n"),
                  ("empty text", 1, ""),
                  ("s UNKNOWN", 1, "s UNKNOWN\n"),
                  ("unknown status", 2, "c x\ns MAYBE\n"),
                  ("two s lines", 2, "s SATISFIABLE\ns SATISFIABLE\n"),
                  ("values not closed by 0", 2, "s SATISFIABLE\nv 1 2\n"),
                  ("values after the final 0", 2, "s SATISFIABLE\nv 1 0 2\n"),
                  ("a second v line after the final 0", 3, "s SATISFIABLE\nv 1 0\nv 2 0\n"),
                  ("a variable twice", 2, "s SATISFIABLE\nv 1 -1 0\n"),
                  ("values with UNSATISFIABLE", 2, "s UNSATISFIABLE\nv 1 0\n"),
                  ("a bad literal", 2, "s SATISFIABLE\nv 1 ~2 0\n"),
                  ("-0 is not a terminator", 2, "s SATISFIABLE\nv 1 -0\n"),
                  ("an out-of-range literal", 2, "s SATISFIABLE\nv 2147483648 0\n"),
                  ("an unexpected line", 2, "s SATISFIABLE\nx 1 0\n")]
      val () = reseed 13
      val () = allOk "parseResult (showResult r) = r for the engine's answers"
                 (300, fn _ => let val f = randMixed 6
                                   val r = case #1 (S.solveWith (cfg S.JeroslowWang) f) of S.SAT m => SOME m | _ => NONE
                               in S.parseResult (S.showResult r) = r end)
    in () end

  (* ================================================================ *)
  (* random formula over variables 1..k *)
  fun randFm (k, depth) : T.fm =
    if depth = 0 orelse rnd 5 = 0 then T.Var (rnd k + 1)
    else
      case rnd 8 of
        0 => T.Not (randFm (k, depth - 1))
      | 1 => T.And (List.tabulate (rnd 4, fn _ => randFm (k, depth - 1)))
      | 2 => T.Or (List.tabulate (rnd 4, fn _ => randFm (k, depth - 1)))
      | 3 => T.Imp (randFm (k, depth - 1), randFm (k, depth - 1))
      | 4 => T.Iff (randFm (k, depth - 1), randFm (k, depth - 1))
      | 5 => T.Xor (randFm (k, depth - 1), randFm (k, depth - 1))
      | 6 => T.And [randFm (k, depth - 1), randFm (k, depth - 1)]
      | _ => T.Or [randFm (k, depth - 1), randFm (k, depth - 1)]

  (* the formula's value written out from the definition of each connective,
     independent of T.eval *)
  fun value mask (T.Var v) = bit (mask, v)
    | value mask (T.Not f) = not (value mask f)
    | value mask (T.And fs) = List.all (value mask) fs
    | value mask (T.Or fs) = List.exists (value mask) fs
    | value mask (T.Imp (a, b)) = not (value mask a) orelse value mask b
    | value mask (T.Iff (a, b)) = value mask a = value mask b
    | value mask (T.Xor (a, b)) = value mask a <> value mask b

  fun tseitin () =
    let
      val () = section "Tseitin: every encoding against the truth table, 6 inputs"
      val k = 6
      val inputs = [1, 2, 3, 4, 5, 6]
      val taut = List.map (fn v => [v, ~v]) inputs   (* makes every input occur *)
      val () = reseed 21
      val fms = List.tabulate (250, fn _ => randFm (k, 4))
      val masks = List.tabulate (64, fn i => Word.fromInt i)
      fun asLits m = List.map (fn v => if bit (m, v) then v else ~v) inputs
      fun trueRows f = List.length (List.filter (fn m => value m f) masks)
      fun satUnder (cl, asm) =
        case #1 (S.solveWith {assumptions = asm, maxDecisions = NONE, heuristic = S.FirstUnassigned} cl) of
          S.SAT _ => true | _ => false
      val () = checkInt "eval agrees with the connectives' definitions on all 64 rows" (0,
                 List.length (List.filter (fn f =>
                   List.exists (fn m => T.eval (fn v => bit (m, v)) f <> value m f) masks) fms))
      val () = check "the formulas are not all trivial"
                 (List.length (List.filter (fn f => let val t = trueRows f in t > 0 andalso t < 64 end) fms) > 100)
      val () = checkInt "encode: under each row, root is forced to the formula's value" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, root, ...} = T.encode {next = k + 1} f
                   in List.exists (fn m =>
                        satUnder (clauses, root :: asLits m) <> value m f
                        orelse satUnder (clauses, ~root :: asLits m) = value m f) masks
                   end) fms))
      val () = checkInt "encode: each row extends to exactly one model (count = 64, and = true rows with root)" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, root, ...} = T.encode {next = k + 1} f
                   in not (S.countModels (taut @ clauses) = 64
                           andalso S.countModels (taut @ [root] :: clauses) = IntInf.fromInt (trueRows f))
                   end) fms))
      val () = checkInt "encodePG: asserting root is satisfiable exactly on the true rows" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, root, ...} = T.encodePG {next = k + 1} f
                   in List.exists (fn m => satUnder (clauses, root :: asLits m) <> value m f) masks
                      orelse List.length (S.projectedModels inputs ([root] :: clauses)) <> trueRows f
                   end) fms))
      val () = checkInt "encodePG never emits more clauses than encode, and uses the same variables" (0,
                 List.length (List.filter (fn f =>
                   let val a = T.encode {next = k + 1} f
                       val b = T.encodePG {next = k + 1} f
                   in not (List.length (#clauses b) <= List.length (#clauses a)
                           andalso #next a = #next b andalso #root a = #root b)
                   end) fms))
      val () = check "encodePG emits strictly fewer clauses on some formula"
                 (List.exists (fn f => List.length (#clauses (T.encodePG {next = k + 1} f))
                                       < List.length (#clauses (T.encode {next = k + 1} f))) fms)
      val () = checkInt "assertFm: models are exactly the true rows, one extension each" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, ...} = T.assertFm {next = k + 1} f
                   in List.exists (fn m => satUnder (clauses, asLits m) <> value m f) masks
                      orelse S.countModels (taut @ clauses) <> IntInf.fromInt (trueRows f)
                   end) fms))
      val () = checkInt "assertFmPG: satisfiable exactly on the true rows" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, ...} = T.assertFmPG {next = k + 1} f
                   in List.exists (fn m => satUnder (clauses, asLits m) <> value m f) masks
                      orelse List.length (S.projectedModels inputs (taut @ clauses)) <> trueRows f
                   end) fms))
      val () = checkInt "fresh variables: numbered from next, and next is returned past the last" (0,
                 List.length (List.filter (fn f =>
                   let val {clauses, root, next} = T.encode {next = 40} f
                       val used = List.filter (fn v => v > k) (varsOf ([root] :: clauses))
                   in not (next >= 40 andalso List.all (fn v => v >= 40 andalso v < next) used
                           andalso List.length used = next - 40)
                   end) fms))

      val () = section "Tseitin: particular cases"
      val () = check "a variable is its own root, no clauses"
                 (T.encode {next = 4} (T.Var 3) = {clauses = [], root = 3, next = 4})
      val () = check "negation costs nothing"
                 (T.encode {next = 4} (T.Not (T.Var 3)) = {clauses = [], root = ~3, next = 4})
      val () = check "And [a, b], the three defining clauses"
                 (T.encode {next = 3} (T.And [T.Var 1, T.Var 2])
                  = {clauses = [[~3, 1], [~3, 2], [3, ~1, ~2]], root = 3, next = 4})
      val () = check "the same under Plaisted-Greenbaum: only root -> a, root -> b"
                 (T.encodePG {next = 3} (T.And [T.Var 1, T.Var 2])
                  = {clauses = [[~3, 1], [~3, 2]], root = 3, next = 4})
      val () = check "And [] is true, Or [] is false"
                 (let val a = T.encode {next = 1} (T.And [])
                      val b = T.encode {next = 1} (T.Or [])
                  in S.countModels ([#root a] :: #clauses a) = 1 andalso S.countModels ([#root b] :: #clauses b) = 0
                     andalso T.eval (fn _ => false) (T.And []) andalso not (T.eval (fn _ => true) (T.Or []))
                  end)
      val () = check "assertFm splits a conjunction of clauses into those clauses"
                 (T.assertFm {next = 4} (T.And [T.Or [T.Var 1, T.Not (T.Var 2)], T.Var 3, T.Imp (T.Var 1, T.Var 3)])
                  = {clauses = [[1, ~2], [3], [~1, 3]], next = 4})
      val () = check "assertFm (Or []) is the empty clause" (T.assertFm {next = 1} (T.Or []) = {clauses = [[]], next = 1})
      val () = checkInt "maxVar" (9, T.maxVar (T.Imp (T.Var 2, T.Xor (T.Not (T.Var 9), T.And [T.Var 4, T.Or []]))))
      val () = checkInt "maxVar of a constant" (0, T.maxVar (T.And []))
      val () = check "Var >= next, Var < 1 and next < 1 raise Malformed"
                 (isMalformed (fn () => T.encode {next = 3} (T.Var 3))
                  andalso isMalformed (fn () => T.encodePG {next = 3} (T.Not (T.Var 0)))
                  andalso isMalformed (fn () => T.assertFm {next = 3} (T.Var ~1))
                  andalso isMalformed (fn () => T.assertFmPG {next = 0} (T.And [])))
      val () = check "running out of variable numbers raises Malformed"
                 (isMalformed (fn () => T.encode {next = 2147483647}
                                 (T.And [T.Iff (T.Var 1, T.Var 2), T.Iff (T.Var 2, T.Var 3)])))
      val () = check "2^31-2 is the last usable fresh variable"
                 (T.encode {next = 2147483646} (T.And [T.Var 1, T.Var 2])
                  = {clauses = [[~2147483646, 1], [~2147483646, 2], [2147483646, ~1, ~2]],
                     root = 2147483646, next = 2147483647}
                  andalso isMalformed (fn () => T.encode {next = 2147483647} (T.And [T.Var 1, T.Var 2])))
    in () end

  (* ================================================================ *)
  fun card () =
    let
      val () = section "Card: every encoding on 0..8 inputs, all k, against binomial sums"
      (* inputs 1..n; the input assignments allowed by the clauses must be
         exactly those whose number of true inputs satisfies `good` *)
      fun exact (enc : C.enc, good : int * int -> bool) n =
        let
          val ins = List.tabulate (n, fn i => i + 1)
          val {clauses, next} = enc {next = n + 1} ins
          val got = S.projectedModels ins clauses
          val expect = List.foldl (op +) 0 (List.tabulate (n + 1, fn j => if good (n, j) then binom (n, j) else 0))
        in
          next >= n + 1
          andalso List.all (fn v => v <= n orelse v < next) (varsOf clauses)
          andalso List.length got = expect
          andalso List.all (fn m => good (n, popcount (maskOf m))) got
        end
      (* additionally: every allowed input assignment extends in one way *)
      fun unique (enc : C.enc, good) n =
        let
          val ins = List.tabulate (n, fn i => i + 1)
          val {clauses, ...} = enc {next = n + 1} ins
          val expect = List.foldl (op +) 0 (List.tabulate (n + 1, fn j => if good (n, j) then binom (n, j) else 0))
        in S.countModels (List.map (fn v => [v, ~v]) ins @ clauses) = IntInf.fromInt expect end
      fun most k (_, j) = j <= k
      fun least k (_, j) = j >= k
      fun exactly k (_, j) = j = k
      val () = List.app (fn (name, enc, good, uniq) =>
                 (allOk (name ^ ": allowed inputs") (9, exact (enc, good));
                  if uniq then allOk (name ^ ": one extension per allowed input") (9, unique (enc, good)) else ()))
                 [("atLeastOne", C.atLeastOne, least 1, true),
                  ("atMostOnePairwise", C.atMostOnePairwise, most 1, true),
                  ("atMostOneSequential", C.atMostOneSequential, most 1, false),
                  ("atMostOneCommander", C.atMostOneCommander, most 1, true),
                  ("atMostOne", C.atMostOne, most 1, false),
                  ("exactlyOne", C.exactlyOne, exactly 1, false),
                  ("xorChain true", C.xorChain true, fn (_, j) => j mod 2 = 1, true),
                  ("xorChain false", C.xorChain false, fn (_, j) => j mod 2 = 0, true)]
      (* k runs over -1 .. 10, so past both ends for every n *)
      val () = List.app (fn (name, enc : int -> C.enc, good : int -> int * int -> bool, uniq) =>
                 (allOk (name ^ ": allowed inputs, k = -1..10")
                    (9 * 12, fn i => exact (enc (i mod 12 - 1), good (i mod 12 - 1)) (i div 12));
                  if uniq
                  then allOk (name ^ ": one extension per allowed input")
                         (9 * 12, fn i => unique (enc (i mod 12 - 1), good (i mod 12 - 1)) (i div 12))
                  else ()))
                 [("atMostK", C.atMostK, most, false),
                  ("atLeastK", C.atLeastK, least, false),
                  ("exactlyK", C.exactlyK, exactly, false),
                  ("atMostKTotalizer", C.atMostKTotalizer, most, true),
                  ("atLeastKTotalizer", C.atLeastKTotalizer, least, true),
                  ("exactlyKTotalizer", C.exactlyKTotalizer, exactly, true)]
      val () = allOk "commander on 9..30 inputs: the models are the empty choice and the n single choices"
                 (22, fn i => let val n = i + 9
                                  val ins = List.tabulate (n, fn j => j + 1)
                                  val {clauses, ...} = C.atMostOneCommander {next = n + 1} ins
                              in S.countModels (List.map (fn v => [v, ~v]) ins @ clauses) = IntInf.fromInt (n + 1) end)
      val () = allOk "totalizer: output j is true exactly when at least j inputs are, n = 0..7"
                 (8, fn n =>
                    let
                      val ins = List.tabulate (n, fn i => i + 1)
                      val {clauses, outputs, next} = C.totalizer {next = n + 1} ins
                      val ms = S.allModels (List.map (fn v => [v, ~v]) ins @ clauses)
                    in
                      List.length outputs = n andalso List.length ms = Word.toInt (pow2 n)
                      andalso List.all (fn v => abs v < next) outputs
                      andalso List.all (fn m =>
                            let
                              fun valOfLit l = let val b = #2 (valOf (List.find (fn (v, _) => v = abs l) m)) in if l > 0 then b else not b end
                              val cnt = List.length (List.filter valOfLit ins)
                            in List.all (fn j => valOfLit (List.nth (outputs, j - 1)) = (cnt >= j))
                                        (List.tabulate (n, fn j => j + 1))
                            end) ms
                    end)

      val () = section "Card: negative and repeated literals, particular outputs"
      (* the list is a multiset of literals over variables 1..4 *)
      val lits = [1, ~2, 3, ~2, 4, ~1]
      fun trueCount m = List.length (List.filter (litTrue m) lits)
      val rows = List.tabulate (16, fn i => Word.fromInt i)
      fun agrees (enc : C.enc, good : int -> bool) =
        let val {clauses, ...} = enc {next = 5} lits
        in List.all (fn m =>
             let val asm = List.map (fn v => if bit (m, v) then v else ~v) [1, 2, 3, 4]
             in (case #1 (S.solveWith {assumptions = asm, maxDecisions = NONE, heuristic = S.MOMS} clauses) of
                   S.SAT _ => true | _ => false) = good (trueCount m)
             end) rows
        end
      val () = List.app (fn (name, enc, good) => check (name ^ " counts a repeated literal twice") (agrees (enc, good)))
                 [("atMostOnePairwise", C.atMostOnePairwise, fn c => c <= 1),
                  ("atMostOneSequential", C.atMostOneSequential, fn c => c <= 1),
                  ("atMostOneCommander", C.atMostOneCommander, fn c => c <= 1),
                  ("exactlyOne", C.exactlyOne, fn c => c = 1),
                  ("atMostK 3", C.atMostK 3, fn c => c <= 3),
                  ("atLeastK 4", C.atLeastK 4, fn c => c >= 4),
                  ("exactlyK 3", C.exactlyK 3, fn c => c = 3),
                  ("atMostKTotalizer 2", C.atMostKTotalizer 2, fn c => c <= 2),
                  ("atLeastKTotalizer 5", C.atLeastKTotalizer 5, fn c => c >= 5),
                  ("exactlyKTotalizer 4", C.exactlyKTotalizer 4, fn c => c = 4),
                  ("xorChain true", C.xorChain true, fn c => c mod 2 = 1),
                  ("xorChain false", C.xorChain false, fn c => c mod 2 = 0)]
      val () = check "atMostOnePairwise [1,2,3]"
                 (C.atMostOnePairwise {next = 4} [1, 2, 3] = {clauses = [[~1, ~2], [~1, ~3], [~2, ~3]], next = 4})
      val () = check "atLeastOne [] is the empty clause" (C.atLeastOne {next = 1} [] = {clauses = [[]], next = 1})
      val () = check "the ladder on n inputs has 3n-4 clauses and n-1 new variables, n = 2..40"
                 (List.all (fn n => let val {clauses, next} = C.atMostOneSequential {next = n + 1} (List.tabulate (n, fn i => i + 1))
                                    in List.length clauses = 3 * n - 4 andalso next = 2 * n end)
                           (List.tabulate (39, fn i => i + 2)))
      val () = check "atMostOne switches from pairwise to the ladder above 5 inputs"
                 (#next (C.atMostOne {next = 6} [1, 2, 3, 4, 5]) = 6 andalso #next (C.atMostOne {next = 7} [1, 2, 3, 4, 5, 6]) = 12)
      val () = check "a bound that cannot be met is the empty clause; one that always holds is empty"
                 (#clauses (C.atMostK ~1 {next = 3} [1, 2]) = [[]] andalso #clauses (C.atMostK 2 {next = 3} [1, 2]) = []
                  andalso #clauses (C.atLeastK 3 {next = 3} [1, 2]) = [[]] andalso #clauses (C.atLeastK 0 {next = 3} [1, 2]) = []
                  andalso #clauses (C.exactlyKTotalizer 3 {next = 3} [1, 2]) = [[]]
                  andalso #clauses (C.xorChain true {next = 1} []) = [[]] andalso #clauses (C.xorChain false {next = 1} []) = [])
      val minInt = ref (valOf Int.minInt)
      val () = check "a literal 0, Int.minInt, or a variable >= next raises Malformed; so does next < 1"
                 (isMalformed (fn () => C.atMostOne {next = 3} [1, 0])
                  andalso isMalformed (fn () => C.atMostK 1 {next = 3} [1, !minInt])
                  andalso isMalformed (fn () => C.atMostOneCommander {next = 3} [1, 2, 3, 4])
                  andalso isMalformed (fn () => C.totalizer {next = 3} [1, ~3])
                  andalso isMalformed (fn () => C.xorChain true {next = 0} [])
                  andalso isMalformed (fn () => C.atLeastOne {next = 2} [2])
                  andalso isMalformed (fn () => C.exactlyOne {next = 2} [1, 5]))
      val () = check "running out of variable numbers raises Malformed"
                 (isMalformed (fn () => C.atMostK 2 {next = 2147483640} [1, 2, 3, 4, 5, 6])
                  andalso isMalformed (fn () => C.atMostOneCommander {next = 2147483647} [1, 2, 3, 4, 5, 6, 7])
                  andalso isMalformed (fn () => C.atMostKTotalizer 2 {next = 2147483646} [1, 2, 3, 4, 5])
                  andalso isMalformed (fn () => C.xorChain true {next = 2147483647} [1, 2, 3, 4]))
    in () end

  (* ================================================================ *)
  fun scale () =
    let
      val () = section "scale: 20,000 variables or clauses"
      val n = 20000
      (* a linear-time check written here: the model as an array over 1..n+5 *)
      fun holdsBig (cnf, m : S.assignment) =
        let
          val a = Array.array (n + 6, false)
          val () = List.app (fn (v, b) => Array.update (a, v, b)) m
        in List.all (List.exists (fn l => if l > 0 then Array.sub (a, l) else not (Array.sub (a, ~l)))) cnf end
      val chain = [1] :: List.tabulate (n - 1, fn i => [~(i + 1), i + 2])
      val () = List.app (fn (hn, h) =>
                 check ("unit chain, " ^ hn ^ ": SAT by 19,999 propagations (the last variable is pure), no decision")
                   (case S.solveWith (cfg h) chain of
                      (S.SAT m, {decisions = 0, propagations = p, conflicts = 0}) =>
                        p = n - 1 andalso List.length m = n andalso List.all #2 m
                    | _ => false))
                 heuristics
      (* x(2i-1) xor x(2i): one decision and one propagation per pair *)
      val pairs = List.concat (List.tabulate (n div 2, fn i => [[2 * i + 1, 2 * i + 2], [~(2 * i + 1), ~(2 * i + 2)]]))
      val () = List.app (fn (hn, h) =>
                 check ("10,000 independent xor pairs, " ^ hn ^ ": 10,000 decisions")
                   (case S.solveWith (cfg h) pairs of
                      (S.SAT m, {decisions = d, propagations = p, conflicts = 0}) =>
                        d = n div 2 andalso p = n div 2 andalso holdsBig (pairs, m)
                    | _ => false))
                 [("FirstUnassigned", S.FirstUnassigned), ("JeroslowWang", S.JeroslowWang)]
      val () = check "a chain that ends in a contradiction is UNSAT"
                 (#1 (S.solveWith (cfg S.JeroslowWang) (chain @ [[~n]])) = S.UNSAT)
      val () = check "satisfies on 20,000 clauses and a 20,000-entry model, and on a model with one value flipped"
                 (case #1 (S.solveWith (cfg S.FirstUnassigned) pairs) of
                    S.SAT m => S.satisfies pairs m
                               andalso not (S.satisfies pairs (List.map (fn (v, b) => (v, if v = 15555 then not b else b)) m))
                  | _ => false)
      val () = check "solveN on the chain"
                 (case S.solveN (n + 5) chain of SOME m => List.length m = n + 5 andalso List.all #2 m | NONE => false)
      val () = check "one clause of 20,000 literals, all but the last assumed false"
                 (let val wide = [List.tabulate (n, fn i => i + 1)]
                  in case S.solveWith {assumptions = List.tabulate (n - 1, fn i => ~(i + 1)), maxDecisions = SOME 0,
                                       heuristic = S.FirstUnassigned} wide of
                       (S.SAT m, _) => holdsBig (wide, m) andalso List.length (List.filter #2 m) = 1
                     | _ => false
                  end)
      val () = checkBool "countModels with 20,000 free variables = 2^20000" (true,
                 S.countModels (List.tabulate (n, fn i => [i + 1, ~(i + 1)])) = IntInf.pow (2, n))
      val () = checkBool "the chain has one model" (true,
                 S.countModels chain = 1 andalso List.length (S.allModels chain) = 1)
      val () = checkInt "projectedModels of the xor pairs onto 10 of the variables" (32,
                 List.length (S.projectedModels [1, 2, 3, 4, 19999, 20000, 7, 8, 501, 502] pairs))
      val () = checkInt "variables of the chain" (n, List.length (S.variables chain))
      val text = S.toDimacsWith {numVars = n} pairs
      val () = check "toDimacsWith / parseDimacsStrict round trip"
                 (S.parseDimacsStrict text = {numVars = n, numClauses = n, clauses = pairs})
      val model = List.tabulate (n, fn i => (i + 1, i mod 7 <> 0))
      val () = check "showResult / parseResult round trip"
                 (S.parseResult (S.showResult (SOME model)) = SOME model)
      val () = check "toLits / fromLits round trip" (S.fromLits (S.toLits model) = model)

      (* a formula nested 20,000 deep: And [x1, Not (And [x2, Not (...)])] *)
      val deep =
        List.foldl (fn (v, f) => T.And [T.Var v, T.Not f]) (T.Var n)
                   (List.tabulate (n - 1, fn i => n - 1 - i))
      val () = checkInt "maxVar of a formula nested 20,000 deep" (n, T.maxVar deep)
      (* with x1 true and the rest false, the innermost And is false, so each
         level is And [xi, Not false-or-true]; only level 1 has xi true *)
      val () = checkBool "eval of it, x1 true and x2 false" (true, T.eval (fn v => v = 1) deep)
      val () = checkBool "eval of it, all false" (false, T.eval (fn _ => false) deep)
      val () = check "encode of it, then solve with x1 true and x2 false: root is true"
                 (let val {clauses, root, next} = T.encode {next = n + 1} deep
                  in next = 2 * n
                     andalso (case #1 (S.solveWith {assumptions = [1, ~2, ~root], maxDecisions = NONE, heuristic = S.FirstUnassigned} clauses) of
                                S.UNSAT => true | _ => false)
                     andalso (case #1 (S.solveWith {assumptions = [1, ~2, root], maxDecisions = NONE, heuristic = S.FirstUnassigned} clauses) of
                                S.SAT _ => true | _ => false)
                  end)
      val () = check "assertFmPG of it is satisfiable"
                 (case #1 (S.solveWith (cfg S.FirstUnassigned) (#clauses (T.assertFmPG {next = n + 1} deep))) of S.SAT _ => true | _ => false)
      val wideAnd = T.And (List.tabulate (n, fn i => if i mod 2 = 0 then T.Var (i + 1) else T.Not (T.Var (i + 1))))
      val () = check "assertFm of a conjunction of 20,000 literals: those unit clauses"
                 (List.length (#clauses (T.assertFm {next = n + 1} wideAnd)) = n
                  andalso S.countModels (#clauses (T.assertFm {next = n + 1} wideAnd)) = 1)

      val ins = List.tabulate (n, fn i => i + 1)
      fun sat (asm, cl) =
        case #1 (S.solveWith {assumptions = asm, maxDecisions = NONE, heuristic = S.FirstUnassigned} cl) of
          S.SAT m => SOME (List.length (List.filter (fn (v, b) => b andalso v <= n) m))
        | _ => NONE
      val () = List.app (fn (name, enc : C.enc) =>
                 check (name ^ " + atLeastOne on 20,000 inputs: exactly one true; two assumed true is UNSAT")
                   (let val {clauses, ...} = enc {next = n + 1} ins
                    in sat ([], ins :: clauses) = SOME 1 andalso sat ([14000], clauses) = SOME 1
                       andalso sat ([3, 19999], clauses) = NONE
                    end))
                 [("atMostOneSequential", C.atMostOneSequential), ("atMostOneCommander", C.atMostOneCommander)]
      val () = check "atMostK 3 on 20,000 inputs: three assumed true is SAT with three, four is UNSAT"
                 (let val {clauses, ...} = C.atMostK 3 {next = n + 1} ins
                  in sat ([5, 10000, 20000], clauses) = SOME 3 andalso sat ([5, 6, 10000, 20000], clauses) = NONE end)
      val () = check "atMostKTotalizer 2 on 20,000 inputs: two is SAT, three is UNSAT"
                 (let val {clauses, ...} = C.atMostKTotalizer 2 {next = n + 1} ins
                  in sat ([5, 20000], clauses) = SOME 2 andalso sat ([5, 6, 20000], clauses) = NONE end)
      val () = check "atLeastKTotalizer 2 on 20,000 inputs: all but one assumed false is UNSAT"
                 (let val {clauses, ...} = C.atLeastKTotalizer 2 {next = n + 1} ins
                  in sat (List.tabulate (n - 1, fn i => ~(i + 1)), clauses) = NONE
                     andalso sat (List.tabulate (n - 2, fn i => ~(i + 1)), clauses) = SOME 2
                  end)
      val () = check "xorChain on 20,000 inputs all assumed true: even parity only"
                 (sat (ins, #clauses (C.xorChain false {next = n + 1} ins)) = SOME n
                  andalso sat (ins, #clauses (C.xorChain true {next = n + 1} ins)) = NONE)
    in () end

  fun runAll () =
    (oldApiGaps (); corpus (); engine (); enumeration (); dimacs ();
     tseitin (); card (); scale ())
end
