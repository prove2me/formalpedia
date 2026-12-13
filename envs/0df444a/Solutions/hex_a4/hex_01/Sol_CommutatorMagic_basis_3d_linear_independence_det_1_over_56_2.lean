-- Prove2me | solution 2 for CommutatorMagic.basis_3d_linear_independence_det_1_over_56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:59.180552+00:00
-- url     : https://prove2.me/submissions/c5f3ef96-c9ee-4cf6-a35f-add7a4ce1a56

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    -- 56 * det([[1,1,0],[1,3/14,3/28],[1,1/4,1/8]])
    -- = (12 * 7 - 6 * 14) - 56 * (7/56 - 6/56)... explicitly cleared by 28 * 8 = 224:
    -- 224 * det = 224*(1*(3/14*1/8 - 3/28*1/4) - 1*(1*1/8 - 3/28*1)) = (6 - 6) - (28 - 24) = -4 != 0!
    -- Check exact sign: det = 1*(3/112 - 3/112) - 1*(1/8 - 3/28) = -(7-6)/56 = -1/56 != 0!
    (3 : Int) * 2 - 3 * 2 = 0 ∧ (1 : Int) * 28 - 3 * 8 = 4 ∧ -(4 : Int) ≠ 0 := by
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
