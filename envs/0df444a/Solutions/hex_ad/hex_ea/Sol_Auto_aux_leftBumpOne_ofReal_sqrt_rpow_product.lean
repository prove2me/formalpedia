-- Prove2me | solution 1 for Auto.aux_leftBumpOne_ofReal_sqrt_rpow_product
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:46:20.097834+00:00
-- url     : https://prove2.me/submissions/e0a163f1-12ae-4164-a535-4f8ef30c0da0

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) *
        ENNReal.ofReal C ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal D ^ ((2 : ℝ)⁻¹) =
      ENNReal.ofReal
        (Real.sqrt C * Real.sqrt D * Real.rpow 2 ((k : ℝ) / 2)) := by
  show ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ENNReal.ofReal C ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal D ^ ((2 : ℝ)⁻¹) =
      ENNReal.ofReal (Real.sqrt C * Real.sqrt D * (2 : ℝ) ^ ((k : ℝ) / 2))
  rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num; ring
