-- Prove2me | solution 2 for MitoAtpModulationCert.exact_mercator_ln_11_10_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.032467+00:00
-- url     : https://prove2.me/submissions/403d8352-10c1-472b-8e91-168f88ed9b45

import Mathlib
theorem solution :
    12000 - 600 + 40 - 3 = 11437 /\
    150 - 75 / 10 = 143 /\
    143 * 80 = 11440 /\
    11437 < 11440 /\
    953 * 120000 < 11437 * 10000 /\
    143 * 10000 < 954 * 1500 := by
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
