-- Prove2me | solution 2 for BarnardSteinerbergerSharp.regime_IV_slope_ratio_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:30.852408+00:00
-- url     : https://prove2.me/submissions/5be4d6bf-3096-4783-b7ee-ea3d9eddf68f

import Mathlib
theorem solution (dN dD : Int) (hd_lo : dD ≤ 4 * dN) :
    dD - 2 * dN ≤ 2 * dN := by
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
