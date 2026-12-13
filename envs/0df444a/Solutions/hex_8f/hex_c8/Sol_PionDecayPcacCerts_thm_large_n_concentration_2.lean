-- Prove2me | solution 2 for PionDecayPcacCerts.thm_large_n_concentration
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:08.126456+00:00
-- url     : https://prove2.me/submissions/c1bef75b-cdf8-494c-86ff-4b7d08f37563

import Mathlib
import Definitions.hex_f2.hex_ea.Def_PionDecayPcacCerts_9SMRRS

open PionDecayPcacCerts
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
