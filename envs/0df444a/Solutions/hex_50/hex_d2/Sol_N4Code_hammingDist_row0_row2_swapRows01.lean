-- Prove2me | solution 1 for N4Code.hammingDist_row0_row2_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:30.504426+00:00
-- url     : https://prove2.me/submissions/a8f54ab3-a860-433c-88c3-4e22a5c53fa4

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b4.hex_5b.Thm_N4Code_swap01_apply0
import Theorems.hex_35.hex_bc.Thm_N4Code_swap01_apply2
import Theorems.hex_3f.hex_9c.Thm_N4Code_row_swapRows01
import Theorems.hex_16.hex_a1.Thm_N4Code_wordTransform_refl_hammingDist

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    hammingDist (row0 (swapRows01Code C)) (row2 (swapRows01Code C)) =
      hammingDist (row1 C) (row2 C) := by
  change hammingDist (row (swapRows01Code C) 0) (row (swapRows01Code C) 2) = hammingDist (row1 C) (row2 C)
  rw [row_swapRows01 C 0, row_swapRows01 C 2]
  rw [wordTransform_refl_hammingDist (swapFlip01 C) (row C (swap01 0)) (row C (swap01 2))]
  rw [swap01_apply0, swap01_apply2]
  rfl
end N4Code
