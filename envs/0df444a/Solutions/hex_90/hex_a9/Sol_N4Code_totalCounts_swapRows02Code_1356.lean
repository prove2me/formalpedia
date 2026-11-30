-- Prove2me | solution 1 for N4Code.totalCounts_swapRows02Code_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:22.6868+00:00
-- url     : https://prove2.me/submissions/2a5f106f-60f3-43c4-a5ce-af033f5eca5b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_3f.hex_da.Thm_N4Code_count_swapRows02Code

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h : totalCounts C {1,3,5,6} = n) :
    totalCounts (swapRows02Code C) {1,3,5,6} = n := by
  simp [totalCounts, Finset.sum_insert] at h ⊢
  rw [count_swapRows02Code C h07 1, count_swapRows02Code C h07 3,
      count_swapRows02Code C h07 5, count_swapRows02Code C h07 6]
  simp [swapVal02]
  omega
end N4Code
