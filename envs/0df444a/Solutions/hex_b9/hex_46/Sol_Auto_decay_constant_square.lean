-- Prove2me | solution 1 for Auto.decay_constant_square
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:24.646254+00:00
-- url     : https://prove2.me/submissions/950e2cd6-de6f-43b1-8e77-82eaab8614f2

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{r0 D x : ℝ} (hr0 : 0 < r0)
    (hD : 0 ≤ D) (hx : 0 < x) :
    x * (2 ^ (1 - 1 / r0) * √D * x ^ (-1 / r0)) ^ (2 : ℕ) =
      2 * D * (2 * x) ^ (1 - 2 / r0) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt hD, ← Real.rpow_natCast (2 ^ (1 - 1 / r0)), ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast (x ^ (-1 / r0)), ← Real.rpow_mul hx.le, Real.mul_rpow h2.le hx.le]
  have e1 : x * x ^ (-1 / r0 * ((2 : ℕ) : ℝ)) = x ^ (1 - 2 / r0) := by
    have : x * x ^ (-1 / r0 * ((2 : ℕ) : ℝ)) = x ^ (1 + -1 / r0 * ((2 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hx, Real.rpow_one]
    rw [this]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ ((1 - 1 / r0) * ((2 : ℕ) : ℝ)) = 2 * 2 ^ (1 - 2 / r0) := by
    rw [show (1 - 1 / r0) * ((2 : ℕ) : ℝ) = 1 + (1 - 2 / r0) by push_cast; ring,
      Real.rpow_add h2, Real.rpow_one]
  calc x * (2 ^ ((1 - 1 / r0) * ((2 : ℕ) : ℝ)) * D * x ^ (-1 / r0 * ((2 : ℕ) : ℝ)))
      = 2 ^ ((1 - 1 / r0) * ((2 : ℕ) : ℝ)) * D * (x * x ^ (-1 / r0 * ((2 : ℕ) : ℝ))) := by ring
    _ = 2 * D * (2 ^ (1 - 2 / r0) * x ^ (1 - 2 / r0)) := by rw [e1, e2]; ring
