-- Prove2me | solution 2 for MitoAtpModulationCert.micro_hotspot_vs_stoichiometric_power_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:52.096941+00:00
-- url     : https://prove2.me/submissions/231240b7-8e50-4c04-bd9a-dd926fd9a8a9

import Mathlib
theorem solution :
    4 * 314 * 3 * 153 = 576504 /\
    576000 < 576504 /\
    5760000000 > 5 * 1000000000 := by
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
