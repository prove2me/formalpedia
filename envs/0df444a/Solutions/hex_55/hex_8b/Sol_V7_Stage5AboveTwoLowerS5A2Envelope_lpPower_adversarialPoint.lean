-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lpPower_adversarialPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:58:10.392799+00:00
-- url     : https://prove2.me/submissions/efe26a82-99ae-4c84-aee5-a88433aa8824

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_ab.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sigma_injective_below
import Theorems.hex_9d.hex_6b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_adversarialPoint_at_unused
import Theorems.hex_1c.hex_2c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_abs_adversarialPoint_at_used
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 0 < p) (hDelta : 0 ≤ data.Delta)
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) :
    O3.lpPower p (adversarialPoint data) =
      (T : ℝ) * data.Delta ^ p := by
  let used : Finset (Fin d) := (Finset.range T).image data.sigma
  have hinj : Set.InjOn data.sigma {i | i < T} :=
    sigma_injective_below data (fun t ht => (hsteps t ht).1)
  unfold O3.lpPower
  calc
    (∑ j, |adversarialPoint data j| ^ p) =
        ∑ j ∈ used, |adversarialPoint data j| ^ p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ used)
      intro j _ hj
      rw [adversarialPoint_at_unused data hj,
        abs_zero, Real.zero_rpow hp.ne']
    _ = ∑ i ∈ Finset.range T,
        |adversarialPoint data (data.sigma i)| ^ p := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    _ = ∑ _i ∈ Finset.range T, data.Delta ^ p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_adversarialPoint_at_used data hDelta hsteps
        (Finset.mem_range.mp hi)]
    _ = (T : ℝ) * data.Delta ^ p := by simp
end V7.Stage5AboveTwoLowerS5A2Envelope
