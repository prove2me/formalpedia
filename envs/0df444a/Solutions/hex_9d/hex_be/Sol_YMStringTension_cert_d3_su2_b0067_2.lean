-- Prove2me | solution 2 for YMStringTension.cert_d3_su2_b0067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:26.585379+00:00
-- url     : https://prove2.me/submissions/935ba86e-1c55-4eb1-83e3-318e1e8dc04f

import Mathlib
import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension
theorem solution : certValid 3 1 6 702885 3524 = true := by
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
