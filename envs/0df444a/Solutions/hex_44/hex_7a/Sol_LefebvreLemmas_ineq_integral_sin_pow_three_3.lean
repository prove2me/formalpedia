-- Prove2me | solution 3 for LefebvreLemmas.ineq_integral_sin_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:56:48.284827+00:00
-- url     : https://prove2.me/submissions/64d18b18-4287-446b-a6f2-416c7a24381b

import Mathlib
set_option autoImplicit false
theorem solution : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3 = 4 / 3 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
