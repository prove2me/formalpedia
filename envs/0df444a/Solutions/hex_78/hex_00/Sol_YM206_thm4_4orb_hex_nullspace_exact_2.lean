-- Prove2me | solution 2 for YM206.thm4_4orb_hex_nullspace_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.236641+00:00
-- url     : https://prove2.me/submissions/af5e44b7-2cbc-4842-9747-0e6e5a34801b

import Mathlib
theorem solution :
    -- c0: 10*1 - 4*6 + 2*16 - 1*18 = 0
    (10 * 1 + 2 * 16 = 4 * 6 + 18) ∧
    -- c2 (x 18): 10*(-1) - 4*(-12) + 2*(-64) - 1*(-90) = 0
    (10 * 1 + 2 * 64 = 4 * 12 + 90) ∧
    -- c4_ax (x 720): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) ∧
    -- c4_dg2 (x 576): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) := by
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
