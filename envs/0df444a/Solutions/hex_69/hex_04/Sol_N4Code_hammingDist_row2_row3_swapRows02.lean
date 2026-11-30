-- Prove2me | solution 1 for N4Code.hammingDist_row2_row3_swapRows02
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:32.499711+00:00
-- url     : https://prove2.me/submissions/9518cf39-838b-4430-b6de-ad19f12cf6d2

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_16.hex_a1.Thm_N4Code_wordTransform_refl_hammingDist
import Theorems.hex_a0.hex_bd.Thm_N4Code_swap02_apply2
import Theorems.hex_db.hex_7d.Thm_N4Code_swap02_apply3
import Theorems.hex_2e.hex_df.Thm_N4Code_row_swapRows02

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    hammingDist (row2 (swapRows02Code C)) (row3 (swapRows02Code C)) =
      hammingDist (row0 C) (row3 C) := by
  change hammingDist (row (swapRows02Code C) 2) (row (swapRows02Code C) 3) = hammingDist (row0 C) (row3 C)
  rw [row_swapRows02 C 2, row_swapRows02 C 3]
  rw [wordTransform_refl_hammingDist (swapFlip02 C) (row C (swap02 2)) (row C (swap02 3))]
  rw [swap02_apply2, swap02_apply3]
  rfl
end N4Code
