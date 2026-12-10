-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.le_cube_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:49:33.219638+00:00
-- url     : https://prove2.me/submissions/f1687585-21e3-44be-83d3-ba82067ff652

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem solution (k N : ℝ) (hk : 1 ≤ k) (hN : 1 ≤ N) : k ≤ k ^ 3 * N := by
  have h1 : k ≤ k ^ 3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) (by linarith : (0:ℝ) ≤ k - 1), sq_nonneg k]
  have h2 : k ^ 3 ≤ k ^ 3 * N := by
    have : 0 ≤ k ^ 3 := by positivity
    nlinarith
  linarith
