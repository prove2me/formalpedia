-- Prove2me | solution 1 for sudoku16_xor_weight55_exterior_catalogue_realized
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:06:08.189743+00:00
-- url     : https://prove2.me/submissions/3239beff-6e68-4097-b6f7-38dd68d3ed70

import Definitions.hex_f3.hex_06.Def_sudoku16_xor_weight55_exterior_witness_columns
import Theorems.hex_2d.hex_bb.Thm_sudoku16_xor_weight55_exterior_witness_coordinates
import Theorems.hex_70.hex_38.Thm_sudoku16_xor_weight55_exterior_witness_clauses_0_10240
import Theorems.hex_d7.hex_85.Thm_sudoku16_xor_weight55_exterior_witness_clauses_10240_20480
theorem solution : ∀ t : Fin 397, ∃ a : Nat → Bool, Weight55Exterior.Model a ∧ Weight55Exterior.Agrees a t ∧ (∀ i : Fin 256, a i.val = Weight55Exterior.layout t i.val) := by
  intro t
  refine ⟨Weight55Exterior.witness t, ?_, sudoku16_xor_weight55_exterior_witness_coordinates t⟩
  intro j hj clear
  by_cases h : j < 10240
  · exact sudoku16_xor_weight55_exterior_witness_clauses_0_10240 t j (Nat.zero_le _) h clear
  · exact sudoku16_xor_weight55_exterior_witness_clauses_10240_20480 t j (by omega) hj clear
