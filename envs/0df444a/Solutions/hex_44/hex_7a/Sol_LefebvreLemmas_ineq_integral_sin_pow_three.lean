-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_sin_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:38.741166+00:00
-- url     : https://prove2.me/submissions/294a400f-b3f0-4161-a0dd-cd622ad5b44e

import Mathlib
set_option autoImplicit false
theorem solution : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3 = 4 / 3 := by
  norm_num [integral_sin_pow_three, Real.cos_pi]
