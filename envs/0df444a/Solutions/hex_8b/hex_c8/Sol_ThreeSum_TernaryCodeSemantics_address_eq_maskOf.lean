-- Prove2me | solution 1 for ThreeSum.TernaryCodeSemantics.address_eq_maskOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:25:48.414078+00:00
-- url     : https://prove2.me/submissions/0b8b4ce3-fcad-4a53-81a8-a066a614b438

import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Theorems.hex_36.hex_8c.Thm_ThreeSum_TernaryCodeSemantics_bitPosition_injective
import Theorems.hex_a5.hex_d6.Thm_ThreeSum_TernaryCodeSemantics_address_eq_sum
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low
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
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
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



set_option autoImplicit false
open ThreeSum ThreeSum.TernaryCodeSemantics
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryAddresses
open ThreeSum.TernaryBankEnumeration ThreeSum.SubsetAddress ThreeSum.MaskErase
set_option maxHeartbeats 2000000
namespace ThreeSum.TernaryCodeSemantics
theorem _root_.solution {N : ℕ} (w : TritWord N) : address w=maskOf (support w) := by
  rw [address_eq_sum]
  unfold maskOf support
  rw [Finset.sum_image (fun a ha b hb h => bitPosition_injective N h)]
  unfold supportPairs
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero,add_zero]
  have hlocal (d : Fin 3) (k : ℕ) :
      digitCode d.val*4^k =
        (if 0<d.val then 2^(2*k) else 0)+(if d=2 then 2^(2*k+1) else 0) := by
    have hpow : 2^(2*k)=4^k := by rw [pow_mul]; norm_num
    fin_cases d <;> norm_num [digitCode,Fin.ext_iff,pow_succ,hpow] <;> omega
  simpa [bitPosition,low,live,Fin.ext_iff] using hlocal (w i) (N-1-i.val)
end ThreeSum.TernaryCodeSemantics
