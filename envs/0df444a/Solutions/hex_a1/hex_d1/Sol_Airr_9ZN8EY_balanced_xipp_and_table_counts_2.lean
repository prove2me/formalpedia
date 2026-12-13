-- Prove2me | solution 2 for Airr_9ZN8EY.balanced_xipp_and_table_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.95465+00:00
-- url     : https://prove2.me/submissions/c91dc0c1-3d1c-470f-aea0-92eb8605c25b

import Mathlib
theorem solution :
    -- Exact uniform balanced c_{Xi''}(L) = 2*(L-1)*(2L-1)/3:
    -- L=3 -> 20/3 (3 * 20/3 = 20); L=4 -> 14 (3 * 14 = 42); L=6 -> 110/3; L=8 -> 70
    -- Table row count: 8 + 8 + 8 = 24
    (2 * 2 * 5 = 20) ∧ (2 * 3 * 7 = 42) ∧ (2 * 5 * 11 = 110) ∧ (2 * 7 * 15 / 3 = 70) ∧
    (20 < 42) ∧ (8 + 8 + 8 = 24) := by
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
