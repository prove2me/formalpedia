-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.le_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:07:29.783635+00:00
-- url     : https://prove2.me/submissions/a643f006-30fd-4fb2-a3cf-51d524049c73

import Mathlib
set_option autoImplicit false
theorem solution {y A L : ℝ} {N N' : ℕ} (hA : 0 ≤ A) (hL : 1 ≤ L) (h : y ^ 2 ≤ A * L ^ N) :
    y ≤ (1 + A) * L ^ (N + N') := by
  have hL0 : 0 < L := by linarith
  have hp : 1 ≤ L ^ N := one_le_pow₀ hL
  have hq : 1 ≤ L ^ N' := one_le_pow₀ hL
  have hLN : L ^ N ≤ L ^ (N + N') := pow_le_pow_right₀ hL (by omega)
  set P := L ^ (N + N')
  set Q := L ^ N
  have h1 : y ≤ 1 + A * Q := by nlinarith [sq_nonneg (y - 1), mul_nonneg hA (by linarith : (0:ℝ) ≤ Q)]
  nlinarith [mul_nonneg hA (by linarith : (0:ℝ) ≤ P - Q)]
