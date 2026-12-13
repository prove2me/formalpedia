-- Prove2me | solution 2 for HolonomySierpinskiCerts.cert_thm3_sg_h4_orientation_band
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:06.32932+00:00
-- url     : https://prove2.me/submissions/cd32339d-3fa6-4d8d-a101-edb108f59ee0

import Mathlib
import Definitions.hex_c2.hex_6e.Def_HolonomySierpinskiCerts_8ZE937

open HolonomySierpinskiCerts
theorem solution : thm3Check = true := by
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
