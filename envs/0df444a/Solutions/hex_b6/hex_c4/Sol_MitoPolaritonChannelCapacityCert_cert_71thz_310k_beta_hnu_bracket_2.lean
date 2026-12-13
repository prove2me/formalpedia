-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_71thz_310k_beta_hnu_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:13.55604+00:00
-- url     : https://prove2.me/submissions/a650ad3e-76f6-48c1-8399-83f3ea51dc26

import Mathlib
theorem solution :
    1099 * (310 * 1380649 * 10) < 100 * (71 * 662607015) /\
    100 * (71 * 662607015) < 1100 * (310 * 1380649 * 10) := by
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
