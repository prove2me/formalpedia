-- Prove2me | solution 2 for ImaginaryBiluLinial.thm8_four_class_mod4_duality_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:49.027749+00:00
-- url     : https://prove2.me/submissions/07d749d2-18e2-44f6-b1f8-f3d97c294911

import Mathlib
import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg
theorem solution :
    (3 < 4) ∧ (3 < 5) ∧ (5 < 8) ∧ (5 < 7) ∧ (7 < 12) ∧ (7 < 16) ∧ (7 < 20) ∧ (7 < 24) := by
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
