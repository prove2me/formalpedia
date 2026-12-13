-- Prove2me | solution 2 for YM69HeavyQuarkDiffusionCerts.qcd_large_n_hq_concentration
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:13.71088+00:00
-- url     : https://prove2.me/submissions/f98076ec-3001-466d-8241-40cc977031d0

import Mathlib
import Definitions.hex_b5.hex_6d.Def_HeavyQuarkDiffusionCerts_9P8AHR

open YM69HeavyQuarkDiffusionCerts
theorem solution : checkLargeN = true := by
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
