-- Prove2me | solution 2 for BealCycle12.level36_36a1_all_primes_ge11_coverage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:37.840646+00:00
-- url     : https://prove2.me/submissions/5e3ce2ca-6ef2-43f4-8581-c5a894a2186f

import Mathlib
import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12
theorem solution (p : Nat) (hp : p >= 11) (hp3 : p % 3 ≠ 0) :
    (p = 13) ∨
    (p % 3 = 1 ∧ p ≠ 13) ∨
    (p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13) := by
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
