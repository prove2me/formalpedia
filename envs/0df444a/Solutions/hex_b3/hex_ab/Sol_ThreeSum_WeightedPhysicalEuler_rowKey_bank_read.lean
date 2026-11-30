-- Prove2me | solution 1 for ThreeSum.WeightedPhysicalEuler.rowKey_bank_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:13:02.520857+00:00
-- url     : https://prove2.me/submissions/42bb3cbf-d60e-4814-8c34-5747da55b8f4

import Definitions.hex_a8.hex_80.Def_Submission_Weighted_EulerMetadata
import Definitions.hex_a3.hex_8b.Def_Submission_ThreeSum_LightTernaryEulerMemo
import Definitions.hex_9e.hex_cd.Def_Submission_ThreeSum_TernaryPartialEuler
import Definitions.hex_4c.hex_b9.Def_Submission_Weighted_PhysicalEuler
import Theorems.hex_f1.hex_1b.Thm_ThreeSum_WeightedPhysicalEuler_ordinal_spec
import Theorems.hex_54.hex_39.Thm_ThreeSum_WeightedPhysicalEuler_physical_bank
import Theorems.hex_e7.hex_96.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_zero
import Theorems.hex_7a.hex_3d.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_bank
import Theorems.hex_42.hex_0a.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_near
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_f5.hex_9e.Thm_ThreeSum_LightTernaryWeightedSum_sum_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_b6.hex_c9.Thm_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_e0.hex_1f.Thm_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightTernaryWeightedSum.sum_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedAddresses.codes_length
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedPhysicalEuler
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
open ThreeSum.WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 3000000
namespace ThreeSum.WeightedPhysicalEuler
theorem _root_.solution {N nb nn T bv nv : ℕ} (Q R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (F : TritWord N → ℤ) (μ : ℕ → ℤ)
    (hsep : bv+nb≤nv) (hnb : 0<nb)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q)
    (hread : ∀ j<nb, μ (bv+j)=F (bankWords j)) (i : Fin N)
    (hk : rowKey R bankWords nearWords nb nn T bv nv i.val<nv) :
    ∃ j<nb, rowKey R bankWords nearWords nb nn T bv nv i.val=bv+j ∧
      μ (rowKey R bankWords nearWords nb nn T bv nv i.val)=
        physicalValue F bankWords nearWords bv nv (rowKey R bankWords nearWords nb nn T bv nv i.val) := by
  by_cases hz : (R i).val=0
  · rw [rowKey_zero R bankWords nearWords i hz]
    refine ⟨0,hnb,by omega,?_⟩
    simpa [physicalValue,physicalWord,show bv<nv by omega] using hread 0 hnb
  · have hp : 0<(R i).val := by omega
    by_cases hr : cacheCost (predecessor R i)≤T
    · have hj := ordinal_spec (hbank _ hr)
      rw [rowKey_bank R bankWords nearWords i hp hr]
      refine ⟨_,hj.1,rfl,?_⟩
      unfold physicalValue
      rw [physical_bank bankWords nearWords hsep hj.1,hread _ hj.1]
    · rw [rowKey_near R bankWords nearWords i hp (by omega)] at hk
      omega
end ThreeSum.WeightedPhysicalEuler
