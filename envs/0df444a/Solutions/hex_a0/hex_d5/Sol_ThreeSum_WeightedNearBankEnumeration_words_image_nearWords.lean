-- Prove2me | solution 1 for ThreeSum.WeightedNearBankEnumeration.words_image_nearWords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:15:57.898559+00:00
-- url     : https://prove2.me/submissions/1f2ba4b0-da65-4d55-9358-754ecbcb50bc

import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Mathlib.Data.List.Forall2
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Theorems.hex_65.hex_b6.Thm_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_74.hex_0c.Thm_ThreeSum_WeightedNearBankEnumeration_wordList_admitted
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_df.hex_f7.Thm_ThreeSum_TernaryEnumeration_mem_words
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_b6.hex_c9.Thm_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_6e.hex_44.Thm_ThreeSum_WeightedBankEnumeration_wordList_digits
import Theorems.hex_16.hex_97.Thm_ThreeSum_WeightedBankEnumeration_wordList_fromList
import Theorems.hex_e0.hex_1f.Thm_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_b1.hex_26.Thm_ThreeSum_WeightedEnumeration_mem_words
import Theorems.hex_bf.hex_97.Thm_ThreeSum_WeightedNearEnumeration_admitted_digits
import Theorems.hex_a1.hex_7f.Thm_ThreeSum_WeightedNearEnumeration_admitted_length
import Theorems.hex_6c.hex_4b.Thm_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_be.hex_66.Thm_ThreeSum_WeightedNearEnumeration_mem_digits
import Theorems.hex_a4.hex_f3.Thm_ThreeSum_WeightedNearEnumeration_mem_words
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedAddresses.codes_length
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] ThreeSum.WeightedNearEnumeration.mem_digits


attribute [local simp] ThreeSum.WeightedNearBankEnumeration.mem_nearWords

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedNearBankEnumeration
open ThreeSum.TernaryJointType ThreeSum.WeightedBankEnumeration
open WeightedCache (Below)
open ThreeSum.WeightedEnumeration (digitCost)
namespace ThreeSum.WeightedNearBankEnumeration
theorem _root_.solution {N : ℕ} (Q : TritWord N) (D : ℕ) :
    (WeightedNearEnumeration.words (wordList Q) D).toFinset =
      (nearWords Q D).image wordList := by
  ext rs
  constructor
  · intro hrs
    have hrs' := List.mem_toFinset.mp hrs
    have had := (WeightedNearEnumeration.mem_words _ _ _).mp hrs'
    have hlen : rs.length=N := (WeightedNearEnumeration.admitted_length had).trans (wordList_length Q)
    have hdigits := WeightedNearEnumeration.admitted_digits (wordList_digits Q) had
    let R := fromList rs hlen hdigits
    have hlist : wordList R=rs := wordList_fromList rs hlen hdigits
    refine Finset.mem_image.mpr ⟨R,?_,hlist⟩
    apply (wordList_admitted Q R).mp
    simpa only [hlist] using had
  · intro hrs
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hrs
    exact List.mem_toFinset.mpr ((WeightedNearEnumeration.mem_words _ _ _).mpr
      ((wordList_admitted Q R).mpr hR))
end ThreeSum.WeightedNearBankEnumeration
