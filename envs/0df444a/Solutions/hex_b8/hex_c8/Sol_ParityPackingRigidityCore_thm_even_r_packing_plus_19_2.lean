-- Prove2me | solution 2 for ParityPackingRigidityCore.thm_even_r_packing_plus_19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:24.083557+00:00
-- url     : https://prove2.me/submissions/a4c9520a-b21d-43cb-be8c-8f9fd7d73a00

import Mathlib
import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore
theorem solution (P u w alpha N : Nat)
    (hN : N = u + w)
    (hbudget : 3 * u + alpha ≤ 3 * P + 1)
    (hw : 3 * w ≤ alpha + 55) :
    N ≤ P + 18 := by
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
