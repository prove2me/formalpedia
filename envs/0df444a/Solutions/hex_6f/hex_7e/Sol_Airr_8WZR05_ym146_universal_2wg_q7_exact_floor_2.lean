-- Prove2me | solution 2 for Airr_8WZR05.ym146_universal_2wg_q7_exact_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.416945+00:00
-- url     : https://prove2.me/submissions/21c9cbb2-6ba9-4940-b22d-ca99a3472df7

import Mathlib
theorem solution :
    -- c_7 = (49 - 7 + 2)/(8*7*6) = 44/336 = 11/84
    -- Aligned Q_7^{lo}(49): 11*42*42/84 - (5*49 + 7)/2 = 231 - 126 = 105
    -- Minimum at m_*^2 = 182/11: 105^2 / 924 - (5*182 + 77)/22 = -1449/44 (cleared denom 924)
    -- Sharpening ratio 105 / (1449/44) = 220 / 69
    Nat.beq (44 * 84) (11 * 336) = true ∧
    Nat.beq (11 * 42 * 42) (84 * 231) = true ∧
    Nat.beq (231 - 126) 105 = true ∧
    Nat.beq (7 * 11 + 105) 182 = true ∧
    Nat.beq (105 * 105 + 21 * 1449) (42 * (5 * 182 + 77)) = true ∧
    Nat.beq (105 * 44 * 69) (1449 * 220) = true := by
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
