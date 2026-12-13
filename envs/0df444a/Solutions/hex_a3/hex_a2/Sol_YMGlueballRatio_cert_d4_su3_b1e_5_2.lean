-- Prove2me | solution 2 for YMGlueballRatio.cert_d4_su3_b1e_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:36.566186+00:00
-- url     : https://prove2.me/submissions/0734083a-231b-42ef-9c0d-30bad94bdd28

import Mathlib
import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio
theorem solution : ratioCertValid 9075 14404 34343 57624 2384 6350 904 1913 = true := by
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
