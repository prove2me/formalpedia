-- Prove2me | solution 2 for D4Index4RGCerts.cert_thm4_mk_halving_and_wilson_bessel_falsification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:06.193958+00:00
-- url     : https://prove2.me/submissions/0119dbf3-6804-48e3-908c-091ea1e4fe54

import Mathlib
import Definitions.hex_0e.hex_b3.Def_D4Index4RGCerts_926BG3

open D4Index4RGCerts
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
