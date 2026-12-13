-- Prove2me | solution 2 for YM175Core.thm21_newton_pivot_davidenko_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.993175+00:00
-- url     : https://prove2.me/submissions/48ead02f-dbb9-4c9c-87a0-71241801214d

import Mathlib
theorem solution :
    -- 1-step Newton-pivot eps^2 gain = 2, universal optimal slice margin omega/(2*omega) = 1/2
    Nat.beq (2 * 1) 2 = true ∧
    -- Pole-model mu = 6*sqrt(2) => mu^2 = 72; 25*omega = 4*sqrt(2) => (25*omega)^2 = 32
    Nat.beq (6 * 6 * 2) 72 = true ∧
    Nat.beq (4 * 4 * 2) 32 = true ∧
    -- Classical NK denominator (40*sqrt(5))^2 = 8000 = 4 * 2 * 100 * 10
    Nat.beq (40 * 40 * 5) (4 * 2 * 100 * 10) = true := by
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
