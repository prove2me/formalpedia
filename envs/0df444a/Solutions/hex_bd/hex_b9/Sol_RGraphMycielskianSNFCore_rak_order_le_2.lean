-- Prove2me | solution 2 for RGraphMycielskianSNFCore.rak_order_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.108542+00:00
-- url     : https://prove2.me/submissions/906d578e-5b76-4867-ba90-938aea2fe07d

import Mathlib
theorem solution (n m k : Nat) (hn : 1 <= n) (hm : n - 1 <= m) (hc : m - (n - 1) <= n - 1) :
    m * (k - 1) + ((n - 1) - (m - (n - 1))) + (m - (n - 1)) + 1 = n + m * (k - 1) := by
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
