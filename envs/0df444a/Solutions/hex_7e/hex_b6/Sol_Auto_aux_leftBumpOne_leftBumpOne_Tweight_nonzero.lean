-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne_Tweight_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:02.69498+00:00
-- url     : https://prove2.me/submissions/22fc7f44-042d-4d22-8c9a-a1eabe7de583

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (by norm_num) _
