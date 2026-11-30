-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne_weight_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:01.505689+00:00
-- url     : https://prove2.me/submissions/10a05e14-ffe7-49f2-b0d0-06a0a40bc8c3

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (by norm_num) _
