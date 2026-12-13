-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm07_petz_third_derivative_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.166646+00:00
-- url     : https://prove2.me/submissions/6be67413-863d-4d58-a307-ef0e0fe4f630

import Mathlib
theorem solution (f2 f3 : Int) :
    -- Cleared by 6: coeff of t^3 in f(1+t) is f3; in (1+t)f((1+t)^{-1}) is -f3 - 3*f2
    (f3 - (-f3 - 3 * f2) = 0) <-> (2 * f3 + 3 * f2 = 0) := by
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
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
