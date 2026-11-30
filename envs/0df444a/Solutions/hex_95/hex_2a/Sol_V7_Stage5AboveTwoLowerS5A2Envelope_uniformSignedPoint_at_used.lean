-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.uniformSignedPoint_at_used
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:11:40.127606+00:00
-- url     : https://prove2.me/submissions/94f9b036-41b7-4367-9c14-91e0179035c8

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ab.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sigma_injective_below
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t)
    {i : ℕ} (hi : i < T) (a : ℝ) :
    uniformSignedPoint data a (data.sigma i) = a * data.xi i := by
  have hinj := sigma_injective_below data hsteps
  unfold uniformSignedPoint
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [coordinateUnit]
  · intro j hj hji
    have hjT := Finset.mem_range.mp hj
    have hsigma : data.sigma j ≠ data.sigma i := by
      intro hs
      exact hji (hinj hjT hi hs)
    simp [coordinateUnit, hsigma.symm]
  · simp [hi]
end V7.Stage5AboveTwoLowerS5A2Envelope
