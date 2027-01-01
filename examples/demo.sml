(* demo.sml - parse a DIMACS instance, solve it, verify the model; then show a
   classic UNSAT instance.  Deterministic: identical output on every run and
   both compilers. *)

structure S = Sat

fun showLit l = (if l < 0 then "-" else "") ^ Int.toString (abs l)
fun showClause c = "(" ^ String.concatWith " | " (List.map showLit c) ^ ")"
fun showCnf cnf = String.concatWith " & " (List.map showClause cnf)

fun showModel m =
  "[" ^ String.concatWith ", "
          (List.map (fn (v, b) => "x" ^ Int.toString v ^ "=" ^ Bool.toString b) m)
  ^ "]"

val dimacs =
  "c a small satisfiable 3-SAT instance\n\
  \p cnf 4 5\n\
  \1 2 0\n\
  \-2 3 0\n\
  \-3 4 0\n\
  \-1 4 0\n\
  \2 -4 0\n"

val () = print "Parsing DIMACS:\n"
val cnf = S.parseDimacs dimacs
val () = print ("  variables : " ^ Int.toString (S.numVars cnf) ^ "\n")
val () = print ("  clauses   : " ^ Int.toString (List.length cnf) ^ "\n")
val () = print ("  formula   : " ^ showCnf cnf ^ "\n")

val () = print "\nSolving with DPLL:\n"
val () =
  case S.solve cnf of
    NONE => print "  UNSAT\n"
  | SOME m =>
      (print ("  SAT, model = " ^ showModel m ^ "\n");
       print ("  verify    = " ^ Bool.toString (S.verify cnf m) ^ "\n"))

val () = print "\nPigeonhole PHP(2,1) -- two pigeons, one hole:\n"
val php = [[1], [2], [~1, ~2]]
val () = print ("  formula   : " ^ showCnf php ^ "\n")
val () = print ("  result    : "
                ^ (case S.solve php of NONE => "UNSAT" | SOME _ => "SAT") ^ "\n")

(* ------------------------------------------------------------------ *)
(* The later additions: array engine, enumeration, strict DIMACS,      *)
(* Tseitin and cardinality encodings.                                  *)

fun showResult (S.SAT m) = "SAT " ^ showModel m
  | showResult S.UNSAT = "UNSAT"
  | showResult S.UNKNOWN = "UNKNOWN"
fun showStats {decisions, propagations, conflicts} =
  Int.toString decisions ^ " decisions, " ^ Int.toString propagations
  ^ " propagations, " ^ Int.toString conflicts ^ " conflicts"

val () = print "\nsolveWith on the same formula:\n"
val () =
  List.app
    (fn (name, asm) =>
       let val (r, st) = S.solveWith {assumptions = asm, maxDecisions = NONE,
                                      heuristic = S.JeroslowWang} cnf
       in print ("  " ^ name ^ ": " ^ showResult r ^ "\n");
          print ("      " ^ showStats st ^ "\n")
       end)
    [("no assumptions ", []), ("assuming -1    ", [~1]), ("assuming -4    ", [~4])]
val () = print ("  models        : " ^ IntInf.toString (S.countModels cnf) ^ "\n")
val () = List.app (fn m => print ("      " ^ showModel m ^ "\n")) (S.allModels cnf)
val () = print ("  onto x1, x2   : "
                ^ String.concatWith " " (List.map showModel (S.projectedModels [1, 2] cnf)) ^ "\n")

val () = print "\nStrict DIMACS:\n"
val () =
  List.app
    (fn text =>
       print ("  " ^ String.toString text ^ "\n      -> "
              ^ ((case S.parseDimacsStrict text of
                    {numVars, numClauses, ...} =>
                      Int.toString numVars ^ " variables, "
                      ^ Int.toString numClauses ^ " clauses")
                 handle S.Dimacs msg => "Dimacs: " ^ msg)
              ^ "\n"))
    ["p cnf 3 2\n1 -3 0\n2 0\n", "p cnf 3 2\n1 -3 0\n", "p cnf 2 1\n1 -3 0\n",
     "p cnf 2 1\n1 ~2 0\n"]
val () = print "  solver output for the formula above:\n"
val () =
  print (String.concat
           (List.map (fn l => if l = "" then "" else "      " ^ l ^ "\n")
              (String.fields (fn c => c = #"\n") (S.showResult (S.solve cnf)))))

val () = print "\nTseitin: (x1 xor x2) -> (x3 & not x1)\n"
local open S.Tseitin in
val fm = Imp (Xor (Var 1, Var 2), And [Var 3, Not (Var 1)])
val full = encode {next = 4} fm
val pg = encodePG {next = 4} fm
val () = print ("  encode   : root " ^ showLit (#root full) ^ ", "
                ^ Int.toString (List.length (#clauses full)) ^ " clauses: "
                ^ showCnf (#clauses full) ^ "\n")
val () = print ("  encodePG : root " ^ showLit (#root pg) ^ ", "
                ^ Int.toString (List.length (#clauses pg)) ^ " clauses\n")
val () = print ("  models of the formula over x1..x3: "
                ^ Int.toString (List.length (S.projectedModels [1, 2, 3]
                                               ([#root full] :: #clauses full)))
                ^ " of 8\n")
end

val () = print "\nCardinality: exactly 2 of x1..x4\n"
val two = S.Card.exactlyKTotalizer 2 {next = 5} [1, 2, 3, 4]
val () = print ("  " ^ Int.toString (List.length (#clauses two)) ^ " clauses, "
                ^ Int.toString (#next two - 5) ^ " new variables\n")
val () =
  List.app
    (fn m => print ("  " ^ String.concatWith " " (List.map showLit (S.toLits m)) ^ "\n"))
    (S.projectedModels [1, 2, 3, 4] (#clauses two))

(* n queens: variable (r-1)*n + c says "a queen on row r, column c" *)
fun queens n =
  let
    fun v (r, c) = (r - 1) * n + c
    val idx = List.tabulate (n, fn i => i + 1)
    val cells = List.concat (List.map (fn r => List.map (fn c => (r, c)) idx) idx)
    fun line keep = List.map v (List.filter keep cells)
    val rows = List.map (fn r => line (fn (r', _) => r' = r)) idx
    val cols = List.map (fn c => line (fn (_, c') => c' = c)) idx
    val diags =
      List.concat
        (List.tabulate (2 * n - 1, fn d =>
           [line (fn (r, c) => r + c = d + 2), line (fn (r, c) => r - c = d + 1 - n)]))
    (* each encoder call starts at the `next` the previous one returned, so
       that their new variables never collide *)
    fun add enc (ls, (acc, next)) =
      let val {clauses, next} = enc {next = next} ls
      in (List.revAppend (clauses, acc), next) end
    val st = List.foldl (add S.Card.exactlyOne) ([], n * n + 1) rows
    val (acc, _) = List.foldl (add S.Card.atMostOne) st (cols @ diags)
  in List.rev acc end

val () = print "\nEight queens (exactlyOne per row, atMostOne per column and diagonal):\n"
val q8 = queens 8
val () =
  case S.solveWith {assumptions = [], maxDecisions = NONE, heuristic = S.JeroslowWang} q8 of
    (S.SAT m, st) =>
      (List.app
         (fn r =>
            print ("  " ^ String.concatWith " "
                           (List.tabulate (8, fn c =>
                              if S.satisfies [[(r * 8) + c + 1]] m then "Q" else "."))
                   ^ "\n"))
         (List.tabulate (8, fn r => r));
       print ("  " ^ showStats st ^ "\n"))
  | _ => print "  no solution\n"
val () = print ("  solutions for n = 4, 5, 6: "
                ^ String.concatWith ", "
                    (List.map (fn n => Int.toString (List.length (S.projectedModels
                                                        (List.tabulate (n * n, fn i => i + 1))
                                                        (queens n))))
                              [4, 5, 6])
                ^ "\n")
