-- Prove2me | solution 2 for Airr_8WZR05.ym146_m6_cancellation_and_s5_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.719036+00:00
-- url     : https://prove2.me/submissions/3022a38c-4714-48b2-873d-fff6624af2d4

import Mathlib
theorem solution :
    -- c_5 = (25 - 5 + 2)/(8*5*4) = 22/160 = 11/80
    -- Aligned Q_5^{lo}(25): 11*20*20/80 - (3*25 + 5)/2 = 55 - 40 = 15 = 3*C(5,4)
    -- Residual D_c(1) = 1/(N^2-1) at N = 3,4,5,6,7
    Nat.beq (22 * 80) (11 * 160) = true ∧
    Nat.beq (11 * 20 * 20) (80 * 55) = true ∧
    Nat.beq (55 - 40) 15 = true ∧
    Nat.beq (3 * 3 - 1) 8 = true ∧
    Nat.beq (4 * 4 - 1) 15 = true ∧
    Nat.beq (5 * 5 - 1) 24 = true ∧
    Nat.beq (6 * 6 - 1) 35 = true ∧
    Nat.beq (7 * 7 - 1) 48 = true := by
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
