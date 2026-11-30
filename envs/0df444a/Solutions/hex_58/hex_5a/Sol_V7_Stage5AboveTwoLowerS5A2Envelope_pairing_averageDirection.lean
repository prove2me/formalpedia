-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.pairing_averageDirection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:59:26.575055+00:00
-- url     : https://prove2.me/submissions/54e04172-7c21-49ed-b6b0-502408a38af1

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_95.hex_2a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_uniformSignedPoint_at_used
import Theorems.hex_a8.hex_ae.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_uniformSignedPoint_at_unused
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
    (hT : 1 ≤ T) (x : Point d) :
    O3.pairing (averageDirection data) x =
      (1 / T) * (Finset.range T).sum
        (fun i => data.xi i * x (data.sigma i)) := by
  let used : Finset (Fin d) := (Finset.range T).image data.sigma
  have hinj := sigma_injective_below data hsteps
  unfold O3.pairing
  calc
    (∑ j, averageDirection data j * x j) =
        ∑ j ∈ used, averageDirection data j * x j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ used)
      intro j _ hj
      rw [show averageDirection data j = 0 by
        exact uniformSignedPoint_at_unused data hj (1 / T)]
      simp
    _ = ∑ i ∈ Finset.range T,
        averageDirection data (data.sigma i) * x (data.sigma i) := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    _ = ∑ i ∈ Finset.range T,
        ((1 / T) * data.xi i) * x (data.sigma i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show averageDirection data (data.sigma i) =
        (1 / T) * data.xi i by
          exact uniformSignedPoint_at_used data hsteps (Finset.mem_range.mp hi) (1 / T)]
    _ = (1 / T) * (Finset.range T).sum
        (fun i => data.xi i * x (data.sigma i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end V7.Stage5AboveTwoLowerS5A2Envelope
