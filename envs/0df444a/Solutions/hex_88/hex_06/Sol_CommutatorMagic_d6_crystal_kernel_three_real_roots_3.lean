-- Prove2me | solution 3 for CommutatorMagic.d6_crystal_kernel_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:52.191496+00:00
-- url     : https://prove2.me/submissions/00e2177f-a36e-4c2e-ac0c-075b21b7a2f7

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    let q : Int → Int := fun u => u * u * u - 90 * u * u + 150 * u - 8
    q 0 < 0 ∧ q 1 > 0 ∧ q 2 < 0 ∧ q 100 > 0 := by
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
