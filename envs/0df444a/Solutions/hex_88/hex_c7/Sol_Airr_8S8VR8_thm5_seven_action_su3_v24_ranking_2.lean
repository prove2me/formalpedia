-- Prove2me | solution 2 for Airr_8S8VR8.thm5_seven_action_su3_v24_ranking
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:55.741036+00:00
-- url     : https://prove2.me/submissions/1fb6a675-6266-4f24-9b31-37a63d0b767b

import Mathlib
theorem solution :
    6484 < 8401 ∧ 8401 < 8533 ∧ 8533 < 8967 ∧ 8967 < 9596 ∧ 9596 < 14694 ∧ 14694 < 15259 := by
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
