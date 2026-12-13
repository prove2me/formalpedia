-- Prove2me | solution 2 for Airr_82VRRK.d4_orbit_counts_and_crossings
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:29.516115+00:00
-- url     : https://prove2.me/submissions/6fb9e420-877c-4822-ac2b-c8cd0c950912

import Mathlib
theorem solution :
    (18 + 48 + 72 + 144 = 282) ∧
    (32 + 282 = 314) ∧
    (0 + 0 + 3 + 12 = 15) ∧
    (12 > 0) ∧
    (15 = 3 + 12 ∧ 32 = 4 + 28 ∧ 84 = 12 + 72) := by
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
