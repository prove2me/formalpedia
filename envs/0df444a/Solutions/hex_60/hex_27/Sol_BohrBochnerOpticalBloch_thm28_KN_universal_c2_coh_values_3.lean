-- Prove2me | solution 3 for BohrBochnerOpticalBloch.thm28_KN_universal_c2_coh_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.741894+00:00
-- url     : https://prove2.me/submissions/816d3f8b-8632-45b2-969d-5502dbb5d036

import Mathlib
theorem solution :
    let num (N : Int) := N * N * N * (N + 2)
    let den (N : Int) := 4 * (N - 1) * (N + 1) * (N + 1)
    (num 2 * 9 = den 2 * 8) /\
    (num 3 * 128 = den 3 * 135) /\
    (num 4 * 25 = den 4 * 32) /\
    (num 5 * 576 = den 5 * 875) := by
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
