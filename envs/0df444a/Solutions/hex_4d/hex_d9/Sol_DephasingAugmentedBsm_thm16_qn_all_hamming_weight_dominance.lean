-- Prove2me | solution 1 for DephasingAugmentedBsm.thm16_qn_all_hamming_weight_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:08:14.186285+00:00
-- url     : https://prove2.me/submissions/4c5345b3-375d-40e4-ac39-f5aa4d4d3dce

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    a * b ^ 2 * (3 * a + b) - b * a ^ 2 * (a + 3 * b) = a * b * (b - a) * (b + a) ∧
    0 ≤ a * b * (b - a) * (b + a) := by
  refine ⟨by grind, ?_⟩
  have h1 : 0 < a * b := int_mul_pos ha (by omega)
  have h2 : 0 ≤ (b - a) * (b + a) := int_mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (a * b) * ((b - a) * (b + a)) := int_mul_nonneg (by omega) h2
  have hrew : a * b * (b - a) * (b + a) = (a * b) * ((b - a) * (b + a)) := by grind
  omega
