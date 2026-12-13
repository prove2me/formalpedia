-- Prove2me | solution 2 for TwistedTorusDoubleLoopCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.868883+00:00
-- url     : https://prove2.me/submissions/a71e7777-ba5a-4755-8f4a-ea4a896c08fc

import Mathlib
import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore
theorem solution :
    lam0OddOdd 1 7 = 198 ∧
    Nat.gcd (3 * 3 + 3 * 15 - 1) (9 * 198) = 1 ∧
    lam0OddOdd 4 4 = 360 ∧
    Nat.gcd (9 * 9 + 9 * 9 - 1) (81 * 360) = 1 ∧
    lam0OddOdd 1 25 = 2052 ∧
    Nat.gcd (3 * 3 + 3 * 51 - 1) (9 * 2052) = 1 ∧
    Nat.gcd 9 (8 - 2) - 1 = 2 ∧
    pellLucas 3 = 7 ∧
    Nat.gcd 7 35 = 7 := by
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
