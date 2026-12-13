-- Prove2me | solution 2 for YM175Core.thm31_signed_commutator_dichotomy_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.475042+00:00
-- url     : https://prove2.me/submissions/58c2eabe-639a-4b9b-ad54-2427c92f1de9

import Mathlib
theorem solution :
    -- At r = p/q: ||G_0||_1 = p*q / (q-p)^2, ||D_mu G_0||_1 = 2*p / (q-p)
    -- r = 1/2 (p=1, q=2): ||G_0||_1 = 2, ||D_mu G_0||_1 = 2
    Nat.beq ((1 * 2) / ((2 - 1) * (2 - 1))) 2 = true ∧
    Nat.beq ((2 * 1) / (2 - 1)) 2 = true ∧
    -- r = 8/9 (p=8, q=9): ||G_0||_1 = 72, ||D_mu G_0||_1 = 16, ratio 2*72 / 16 = 9
    Nat.beq ((8 * 9) / ((9 - 8) * (9 - 8))) 72 = true ∧
    Nat.beq ((2 * 8) / (9 - 8)) 16 = true ∧
    Nat.beq ((2 * 72) / 16) 9 = true ∧
    -- Exact C^1 quadratic-spline compression min(2M - 1, q/(q-p)):
    Nat.beq (Nat.min (2 * 3 - 1) 9) 5 = true ∧
    Nat.beq (Nat.min (2 * 8 - 1) 9) 9 = true ∧
    Nat.beq (Nat.min (2 * 16 - 1) 16) 16 = true ∧
    -- Strictly beats C^0 cap = 2 for M >= 2 and 1/(1-r) > 2
    Nat.blt 2 5 = true ∧
    Nat.blt 2 9 = true := by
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
