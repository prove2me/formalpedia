-- Prove2me | solution 2 for FiniteFreeOttoVillani.strong_convexity_hwi_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.17704+00:00
-- url     : https://prove2.me/submissions/8e137187-4d8a-46c3-a11f-144e0ce5c9df

import Mathlib
theorem solution (kappa dF ip G W : Int)
    (hconv : 2 * dF ≤ 2 * ip - kappa * (W * W))
    (hcs : ip ≤ G * W) :
    2 * dF ≤ 2 * (G * W) - kappa * (W * W) := by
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
