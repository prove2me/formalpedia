-- Prove2me | solution 2 for D4DiamagneticVextCSCerts.cert_thm4_combes_thomas_infinite_basin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:06.315019+00:00
-- url     : https://prove2.me/submissions/a14724eb-60e4-4c40-bde4-80a126edc364

import Mathlib
import Definitions.hex_58.hex_16.Def_D4DiamagneticVextCSCerts_96HTC8

open D4DiamagneticVextCSCerts
theorem solution : thm4Check = true := by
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
