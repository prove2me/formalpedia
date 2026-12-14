-- Prove2me | solution 1 for sudoku16_xor_weight55_trace_cnf_unsat
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:03:19.447774+00:00
-- url     : https://prove2.me/submissions/a7844d9c-b79c-441c-997e-bb5f6ed3e414
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Theorems.hex_27.hex_9b.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula
import Theorems.hex_66.hex_9a.Thm_sudoku16_xor_weight55_trimmed_core_unsat
theorem solution : Weight55CNF.formula.Unsat := by
  intro a
  cases h : Weight55CNF.formula.eval a with
  | false => rfl
  | true =>
    exact False.elim (sudoku16_xor_weight55_trimmed_core_unsat a (fun j hj => sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula a h j (Nat.zero_le _) hj))
