-- Prove2me | solution 1 for DephasingAugmentedBsm.thm12_thermal_qubit_am_gm_dip_and_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:07:06.586568+00:00
-- url     : https://prove2.me/submissions/27daaa98-a8b9-4756-97ad-2fd09159dcd6

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_36.hex_c4.Thm_DephasingAugmentedBsm_int_sq_nonneg

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (a : Int) :
    (3 * a ^ 2 + 2) ^ 2 - 24 * a ^ 2 = (3 * a ^ 2 - 2) ^ 2 ∧
    0 ≤ (3 * a ^ 2 - 2) ^ 2 ∧
    -- Witness 1: p=3/4, g=1/4 at kap=1/2 -> qubitSecularHom > 0 => det(A - 1/2 G) < 0 => k_cb < 1/2
    0 < qubitSecularHom 3 1 2 4 ∧
    -- Witness 2: p=99/100, g=8/100 at kap=9/100 -> qubitSecularHom > 0 => k_cb < 9/100 (82% loss from 1/2!)
    0 < qubitSecularHom 99 8 9 100 := by
  refine ⟨by grind, ?_, ?_, ?_⟩
  · have hsq := int_sq_nonneg (3 * a ^ 2 - 2)
    have hrew : (3 * a ^ 2 - 2) ^ 2 = (3 * a ^ 2 - 2) * (3 * a ^ 2 - 2) := by grind
    omega
  · unfold qubitSecularHom; decide
  · unfold qubitSecularHom; decide
