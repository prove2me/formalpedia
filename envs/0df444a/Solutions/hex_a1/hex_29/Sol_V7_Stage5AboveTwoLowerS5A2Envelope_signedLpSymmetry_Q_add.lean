-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_Q_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:54:36.134455+00:00
-- url     : https://prove2.me/submissions/d2c9b273-84e9-447f-8d4b-db263d63491e

import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Theorems.hex_01.hex_9c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_eq_zero_of_pairing_dual_images_zero
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ}
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x y : Point d) : Q (x + y) = Q x + Q y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_pairing_dual_images_zero hsym
  intro i
  have hp := hsym.2.2
  have hxy := hp (coordinateUnit i) (x + y)
  have hx := hp (coordinateUnit i) x
  have hy := hp (coordinateUnit i) y
  change O3.pairing (Qdual (coordinateUnit i))
    (Q (x + y) - (Q x + Q y)) = 0
  have hlin : O3.pairing (Qdual (coordinateUnit i))
      (Q (x + y) - (Q x + Q y)) =
      O3.pairing (Qdual (coordinateUnit i)) (Q (x + y)) -
        (O3.pairing (Qdual (coordinateUnit i)) (Q x) +
          O3.pairing (Qdual (coordinateUnit i)) (Q y)) := by
    simp [O3.pairing, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
  rw [hlin]
  change pairing (Qdual (coordinateUnit i)) (Q (x + y)) -
    (pairing (Qdual (coordinateUnit i)) (Q x) +
      pairing (Qdual (coordinateUnit i)) (Q y)) = 0
  rw [hxy, hx, hy]
  simp [pairing_coordinateUnit]
end V7.Stage5AboveTwoLowerS5A2Envelope
