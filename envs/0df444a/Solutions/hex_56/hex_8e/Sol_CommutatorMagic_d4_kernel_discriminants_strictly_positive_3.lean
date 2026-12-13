-- Prove2me | solution 3 for CommutatorMagic.d4_kernel_discriminants_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:51.338068+00:00
-- url     : https://prove2.me/submissions/10d01b08-b130-4629-a4b0-3962a991fae8

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    (12 : Int) * 12 - 4 * 1 = 140 ∧
    (48 : Int) * 48 - 4 * 3 * 25 = 2004 ∧
    (8 : Int) * 8 * 5 - 4 * 2 = 312 := by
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
