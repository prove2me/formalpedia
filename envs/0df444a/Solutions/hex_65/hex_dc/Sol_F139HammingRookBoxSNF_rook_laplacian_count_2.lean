-- Prove2me | solution 2 for F139HammingRookBoxSNF.rook_laplacian_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:03.733405+00:00
-- url     : https://prove2.me/submissions/a0839052-d336-4f3f-9910-19c8836dd979

import Mathlib
theorem solution (m n : Int) :
    (m + n - 2) + (m * n - 2 * m - 2 * n + 5) + (m - 2) + (n - m) + (m - 2) + 1 = m * n := by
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
