-- Prove2me | solution 1 for Auto.ennreal_root_constant_eq
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:18.040324+00:00
-- url     : https://prove2.me/submissions/ae1a33c6-da40-4e5a-8088-c58efcba4090

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{C q r : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hr : 0 < r) :
    (ENNReal.ofReal (C ^ r * q)) ^ r⁻¹ =
      ENNReal.ofReal (C * q ^ (1 / r)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) hq, ← Real.rpow_mul hC, mul_inv_cancel₀ hr.ne', Real.rpow_one,
    one_div]
