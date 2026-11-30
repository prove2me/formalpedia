-- Prove2me | solution 1 for BalanceSpecification.exists_sGap_specification_with_pressure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:37:14.273904+00:00
-- url     : https://prove2.me/submissions/d40c6461-b720-43c5-9d5e-071cb8d1de6a

module
public import Definitions.hex_16.hex_ce.Def_BalanceSpecificaton_ProductShift
public import Definitions.hex_64.hex_c6.Def_BalanceSpecificaton_EntropyRealization
public import Definitions.hex_99.hex_ea.Def_BalanceSpecificaton_SGapEntropy
public import Mathlib.Tactic
public import Definitions.hex_e9.hex_56.Def_BalanceSpecificaton_EntropyModel
public import Theorems.hex_81.hex_4b.Thm_BalanceSpecification_exists_bounded_gap_expansion_one
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_cf.hex_12.Thm_BalanceSpecification_mem_renewalFinset
public import Theorems.hex_6d.hex_00.Thm_BalanceSpecification_mem_renewalGaps
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_6e.hex_a6.Thm_BalanceSpecification_nil_mem_generatedWords
public import Theorems.hex_cd.hex_e3.Thm_BalanceSpecification_periodicConfiguration_shift
public import Theorems.hex_d2.hex_4a.Thm_BalanceSpecification_renewalCount_zero
public import Theorems.hex_6c.hex_98.Thm_BalanceSpecification_sGapListConcat_cons
public import Theorems.hex_c8.hex_c8.Thm_BalanceSpecification_sGapListConcat_nil
public import Theorems.hex_3f.hex_45.Thm_BalanceSpecification_sGap_hasSpecification_of_bounded_gaps_of_zero_mem
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_renewalFinset
attribute [local simp] BalanceSpecification.mem_renewalGaps
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.nil_mem_generatedWords
attribute [local simp] BalanceSpecification.periodicConfiguration_shift
attribute [local simp] BalanceSpecification.renewalCount_zero
attribute [local simp] BalanceSpecification.sGapListConcat_cons
attribute [local simp] BalanceSpecification.sGapListConcat_nil
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
namespace BalanceSpecification
theorem _root_.solution
    [TopologicalSpace Bool] [DiscreteTopology Bool]
    {h : ℝ} (hh : 0 < h) (hsmall : h < Real.log 2) :
    ∃ S : Set ℕ, 0 ∈ S ∧ HasBoundedSuccessiveGaps S ∧
      (∑' s : S, (Real.exp h ^ (s.val + 1))⁻¹) = 1 ∧
      HasSpecification (sGapShift S) := by
  have hβ1 : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
  have hβ2 : Real.exp h < 2 := by
    simpa only [Real.exp_log (show (0 : ℝ) < 2 by norm_num)] using
      Real.exp_lt_exp.mpr hsmall
  obtain ⟨S, h0, hgap, hpressure⟩ := exists_bounded_gap_expansion_one hβ1 hβ2
  exact ⟨S, h0, hgap, hpressure, sGap_hasSpecification_of_bounded_gaps_of_zero_mem h0 hgap⟩
end BalanceSpecification
