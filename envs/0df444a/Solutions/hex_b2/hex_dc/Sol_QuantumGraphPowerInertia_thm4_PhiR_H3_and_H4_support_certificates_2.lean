-- Prove2me | solution 2 for QuantumGraphPowerInertia.thm4_PhiR_H3_and_H4_support_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:37.502382+00:00
-- url     : https://prove2.me/submissions/86e9fc53-24e5-454b-a9bf-2b50636fa7ce

import Mathlib
import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia
theorem solution :
    checkPhiRSupportAndSym 3 = true ∧ checkPhiRSupportAndSym 4 = true := by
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
