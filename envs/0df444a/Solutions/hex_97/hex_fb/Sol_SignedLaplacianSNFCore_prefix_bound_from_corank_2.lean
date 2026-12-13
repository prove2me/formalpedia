-- Prove2me | solution 2 for SignedLaplacianSNFCore.prefix_bound_from_corank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:52.180521+00:00
-- url     : https://prove2.me/submissions/fb1432a3-0910-4ea5-aa6f-61319b79fda4

import Mathlib
theorem solution (n m r : Nat) (hmn : n <= m) (hm2 : m <= 2 * n)
    (hr : r <= m - n) : 2 * n - m <= n - r := by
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
