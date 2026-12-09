-- Prove2me | solution 1 for BoundInfo.eq_E_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:17:42.904223+00:00
-- url     : https://prove2.me/submissions/fba9da26-408e-4b92-9e97-935fb2dd510a

import Mathlib
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

theorem solution :
    BoundInfo.tableISlice (some 0) = (2 / 3 : ℝ) • BoundInfo.matA - (1 / 6 : ℝ) • BoundInfo.matB ∧
    BoundInfo.tableISlice (some 1) = -(1 / 6 : ℝ) • BoundInfo.matA + (2 / 3 : ℝ) • BoundInfo.matB ∧
    BoundInfo.tableISlice none = (1 / 2 : ℝ) • BoundInfo.matA + (1 / 2 : ℝ) • BoundInfo.matB := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BoundInfo.tableISlice, BoundInfo.matA, BoundInfo.matB] <;> norm_num
