-- Prove2me | solution 2 for YM173Core.thm21_dk_obstruction_and_allN_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.82008+00:00
-- url     : https://prove2.me/submissions/fd51604f-0520-4178-bd31-e970e5037271

import Mathlib
theorem solution :
    -- Sharp crossing integers: 98 < 99 and 98^2 = 9604, 99^2 = 9801
    Nat.blt 98 99 = true ∧
    Nat.beq (98 * 98) 9604 = true ∧
    Nat.beq (99 * 99) 9801 = true ∧
    -- Certified lower bound on 2 ln 2 (1.386294) strictly exceeds upper bound on pi^2 / 8 (1.233701)
    Nat.blt 1233701 (2 * 693147) = true ∧
    -- All-N N_0 = 11 denominator 11^2 = 121 and Casimir r=2 numerator factor 2*11^2 - 2*11 - 4 = 216
    Nat.beq (11 * 11) 121 = true ∧
    Nat.beq (2 * 121 - 22 - 4) 216 = true := by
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
