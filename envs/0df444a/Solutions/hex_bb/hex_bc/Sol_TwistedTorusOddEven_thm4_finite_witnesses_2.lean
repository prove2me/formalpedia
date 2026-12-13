-- Prove2me | solution 2 for TwistedTorusOddEven.thm4_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:23.94939+00:00
-- url     : https://prove2.me/submissions/83f6427f-5b1c-4909-9f11-9490b2a1eb3a

import Mathlib
import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven
theorem solution :
    lam0 1 4 = 63 ∧
    chebA 1 2 = 49 ∧
    chebB 1 2 = 109 ∧
    lam0 2 6 = 250 ∧
    chebA 2 3 = 1952 ∧
    lam0 4 10 = 1296 ∧
    gaussMu 3 9 = 1 ∧
    gaussMu 6 9 = 2 ∧
    gaussMu 4 5 = 2 ∧
    (1 + 2 * 4 * 3 + 2 * gaussMu 3 9 = 27) ∧
    (1 + 2 * 4 * 6 + 2 * gaussMu 6 9 = 53) ∧
    (1 + 2 * 2 * 4 + 2 * gaussMu 4 5 = 21) := by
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
