-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.two_mul_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:12.360963+00:00
-- url     : https://prove2.me/submissions/a5a8c83b-3d46-4149-80c0-ee3cc76e3a0f

import Mathlib
set_option autoImplicit false

theorem solution (a : ℝ) (h : 2 ≤ a) : 2 * a ≤ a ^ 2 := by
  nlinarith
