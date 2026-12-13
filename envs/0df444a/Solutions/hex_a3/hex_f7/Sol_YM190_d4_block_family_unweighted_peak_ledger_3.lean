-- Prove2me | solution 3 for YM190.d4_block_family_unweighted_peak_ledger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.535517+00:00
-- url     : https://prove2.me/submissions/09921670-047a-46f0-b43a-aee41215a3d7

import Mathlib
theorem solution :
    (0 < 28) ∧
    (7 < 28) ∧
    (88 < 28 * 9) ∧
    (392 < 28 * 15) ∧
    (452 < 28 * 17) ∧
    (840 < 28 * 31) ∧
    (53 < 28 * 2) ∧
    (1190 < 28 * 46) ∧
    (25 < 28) ∧
    (160 < 28 * 7) ∧
    (40 < 28 * 3) := by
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
