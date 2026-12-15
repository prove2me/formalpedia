-- Prove2me | solution 1 for sudoku16_xor_weight55_eight_panels_force_exterior_layout
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:34:13.986134+00:00
-- url     : https://prove2.me/submissions/42ebb0b0-a845-4969-ac52-a1c3e3748084

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys
import Theorems.hex_54.hex_3f.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout_0_133
import Theorems.hex_b3.hex_5b.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout_133_265
import Theorems.hex_cb.hex_60.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout_265_397
theorem solution : ∀ (a : Nat → Bool) (t : Fin 397), Weight55Exterior.Model a → ExteriorKeys.Matches a t → Weight55Exterior.Agrees a t := by
  intro a t m k
  by_cases x : t.val < 133
  · exact sudoku16_xor_weight55_eight_panels_force_exterior_layout_0_133 t (Nat.zero_le _) x a m k
  by_cases y : t.val < 265
  · exact sudoku16_xor_weight55_eight_panels_force_exterior_layout_133_265 t (by omega) y a m k
  · exact sudoku16_xor_weight55_eight_panels_force_exterior_layout_265_397 t (by omega) t.isLt a m k
