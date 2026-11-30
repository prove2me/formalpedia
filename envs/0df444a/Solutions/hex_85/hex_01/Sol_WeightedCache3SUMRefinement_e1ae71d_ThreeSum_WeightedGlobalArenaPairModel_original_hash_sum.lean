-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPairModel.original_hash_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:17:14.530865+00:00
-- url     : https://prove2.me/submissions/3d03812a-de3f-44cf-90af-2bc57660b1fa

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_59.hex_ef.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceModel
import Definitions.hex_b8.hex_3e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaQueryNative
import Definitions.hex_63.hex_2b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativePairMoments
import Definitions.hex_21.hex_3d.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPairModel
import Theorems.hex_71.hex_72.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPairModel_left_hash
import Theorems.hex_8f.hex_15.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPairModel_right_hash
import Theorems.hex_74.hex_3f.Thm_ThreeSum_TernaryCoverLocal_hashes_add
import Theorems.hex_37.hex_b6.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryModel_target_row
import Theorems.hex_e7.hex_d5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSourceModel_original_rows


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPairModel
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaSourceSetup
open WeightedGlobalNativePairMoments WeightedGlobalArenaSourceModel TernaryCoverLocal
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input)
variable {maps τ cap localQ I}
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPairModel
theorem _root_.solution {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i)
    (B C O : ℕ→Fin r→ZMod p)
    (hB : ∀ j<I.nB, I.leftInput j=(TernaryExtensionEncoding.coefficientCode (B j) : ℤ))
    (hC : ∀ j<I.nC, I.rightInput j=(TernaryExtensionEncoding.coefficientCode (C j) : ℤ))
    (hO : ∀ j<I.requesterCount, I.targets j=(TernaryExtensionEncoding.coefficientCode (O j) : ℤ)) :
    B x.val.1.1+C x.val.2.1=
      O (WeightedGlobalArenaQueryModel.descriptor maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1 := by
  obtain ⟨jL,hjL,hL⟩ := WeightedGlobalArenaSourceModel.original_rows maps cap I false B hB _ (left_mem x)
  obtain ⟨jR,hjR,hR⟩ := WeightedGlobalArenaSourceModel.original_rows maps cap I true C hC _ (right_mem x)
  have heL : jL=leftIndex x := Fin.ext hjL
  have heR : jR=rightIndex x := Fin.ext hjR
  rw [heL] at hL
  rw [heR] at hR
  have ho := WeightedGlobalArenaQueryModel.target_row maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩
    (O (WeightedGlobalArenaQueryModel.descriptor maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1)
    (hO _ (WeightedGlobalArenaQueryModel.descriptor_spec maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1)
  rw [hL,hR,←ho]
  funext t
  change WeightedGlobalCanonicalSourceBank.nativeRow false maps cap (leftIndex x) t+
    WeightedGlobalCanonicalSourceBank.nativeRow true maps cap (rightIndex x) t=_
  rw [left_hash hi x t,right_hash hi x t,TernaryCoverLocal.hashes_add]
  rfl
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPairModel
