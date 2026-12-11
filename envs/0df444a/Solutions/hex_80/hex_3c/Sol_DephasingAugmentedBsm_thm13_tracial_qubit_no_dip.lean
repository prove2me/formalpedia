-- Prove2me | solution 1 for DephasingAugmentedBsm.thm13_tracial_qubit_no_dip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:07:23.245479+00:00
-- url     : https://prove2.me/submissions/c6c51d47-f932-4d0e-a4f5-fef1f5cd85c6

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (G : Int) (hG : 0 < G) :
    qubitSecularHom 1 G 1 2 = -2 * (G * G) ∧
    qubitSecularHom 1 G 1 2 < 0 ∧
    qubitSecularHom 2 4 3 4 = 0 := by
  have h1 : qubitSecularHom 1 G 1 2 = -2 * (G * G) := by unfold qubitSecularHom; grind
  have hG2 : 0 < G * G := int_mul_pos hG hG
  refine ⟨h1, by omega, ?_⟩
  unfold qubitSecularHom; decide
