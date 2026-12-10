-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.margin_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:32:59.295278+00:00
-- url     : https://prove2.me/submissions/f9c239b6-a69e-443a-a4f5-fad0522c24d8

import Mathlib
theorem solution (r : ℕ) (c s : ℝ) (hr : 2 ≤ r) (hc : 0 ≤ c) (h : 100 * (r : ℝ) ^ 2 * c ≤ s) : 128 * c ≤ s := by
  have : (2:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg hc (by nlinarith : (0:ℝ) ≤ (r:ℝ)^2 - 4)]
