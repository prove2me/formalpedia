-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:46:26.600487+00:00
-- url     : https://prove2.me/submissions/92d2312c-a44c-48da-938a-fe4eaeb05ca1

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) :
    (ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) *
      (ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) := by
  show (ENNReal.ofReal ((2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) *
      (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2))
  have hp1 : 0 < (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hp2 : 0 < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_inv_of_pos hp2,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; ring
