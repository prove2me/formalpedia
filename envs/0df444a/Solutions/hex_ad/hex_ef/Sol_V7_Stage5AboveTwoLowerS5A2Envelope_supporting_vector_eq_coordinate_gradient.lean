-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.supporting_vector_eq_coordinate_gradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:55:37.945145+00:00
-- url     : https://prove2.me/submissions/e79c6304-7798-4423-a19a-2469af8e7c04

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (f : Point d → ℝ) (gradient : Point d → Point d) (x g : Point d)
    (hgradient : O3.IsCoordinateGradient f gradient)
    (hsupport : ∀ z, f x + O3.pairing g (z - x) ≤ f z) :
    g = gradient x := by
  let F : Point d → ℝ := fun z => f z - pairingCLM g z
  have hmin : ∀ z, F x ≤ F z := by
    intro z
    have hs := hsupport z
    dsimp [F]
    rw [pairingCLM_apply, pairingCLM_apply]
    simp only [O3.pairing, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at hs ⊢
    linarith
  have hlocal : IsLocalMin F x := Filter.Eventually.of_forall hmin
  have hder : HasFDerivAt F
      (pairingCLM (gradient x) - pairingCLM g) x := by
    have hfder : HasFDerivAt f (pairingCLM (gradient x)) x := by
      convert (hgradient x).1.hasFDerivAt using 1
      ext h
      simpa [pairingCLM_apply] using ((hgradient x).2 h).symm
    exact hfder.sub (pairingCLM g).hasFDerivAt
  have hzero := hlocal.hasFDerivAt_eq_zero hder
  funext i
  have happ := congrArg (fun L : Point d →L[ℝ] ℝ => L (coordinateUnit i)) hzero
  simp only [sub_apply, pairingCLM_apply, ContinuousLinearMap.zero_apply] at happ
  simp [O3.pairing, coordinateUnit] at happ
  linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
