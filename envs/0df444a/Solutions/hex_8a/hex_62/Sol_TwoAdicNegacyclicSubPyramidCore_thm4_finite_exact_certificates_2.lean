-- Prove2me | solution 2 for TwoAdicNegacyclicSubPyramidCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:59.408486+00:00
-- url     : https://prove2.me/submissions/aee77fed-c69f-4409-8b81-955cd1e551bf

import Mathlib
import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore
theorem solution :
    (2 * 5 * 4 - 4 = 36 ∧ 2 * 7 * 6 - 6 = 78 ∧ 2 * 9 * 8 - 8 = 136) ∧
    (closingFactor ((4 / Nat.gcd 4 6) * 7) = 0 ∧
     closingFactor ((3 / Nat.gcd 3 6) * 7) = 2 ∧
     closingFactor ((8 / Nat.gcd 8 12) * 13) = 0 ∧
     closingFactor ((6 / Nat.gcd 6 8) * 9) = 2) ∧
    (Nat.gcd 3 9 = 3 ∧ 2 * Nat.gcd 3 9 - 1 = 5 ∧
     Nat.gcd 6 9 = 3 ∧ 6 / Nat.gcd 6 9 = 2 ∧
     Nat.gcd 5 15 = 5 ∧ 2 * Nat.gcd 5 15 - 1 = 9) := by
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
