-- Prove2me | solution 1 for N4Code.hammingDist_row1_row3_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:17.965051+00:00
-- url     : https://prove2.me/submissions/3bbdb75f-b002-443c-a4d3-7c3df7e91477

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_cf.hex_1a.Thm_N4Code_swap01_apply1
import Theorems.hex_d0.hex_10.Thm_N4Code_swap01_apply3
import Theorems.hex_3f.hex_9c.Thm_N4Code_row_swapRows01
import Theorems.hex_16.hex_a1.Thm_N4Code_wordTransform_refl_hammingDist

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    hammingDist (row1 (swapRows01Code C)) (row3 (swapRows01Code C)) =
      hammingDist (row0 C) (row3 C) := by
  change hammingDist (row (swapRows01Code C) 1) (row (swapRows01Code C) 3) = hammingDist (row0 C) (row3 C)
  rw [row_swapRows01 C 1, row_swapRows01 C 3]
  rw [wordTransform_refl_hammingDist (swapFlip01 C) (row C (swap01 1)) (row C (swap01 3))]
  rw [swap01_apply1, swap01_apply3]
  rfl
end N4Code
