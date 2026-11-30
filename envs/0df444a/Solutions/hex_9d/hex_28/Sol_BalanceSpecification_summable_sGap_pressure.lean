-- Prove2me | solution 1 for BalanceSpecification.summable_sGap_pressure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:52:42.480465+00:00
-- url     : https://prove2.me/submissions/e7ec4a4f-fb83-4703-96ae-895f034503f6

module
public import Definitions.hex_99.hex_ea.Def_BalanceSpecificaton_SGapEntropy
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
public import Definitions.hex_bc.hex_ae.Def_BalanceSpecificaton_SGapBSM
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
open Filter Set
open scoped Topology
namespace BalanceSpecification
theorem _root_.solution {S : Set ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun s : S => q^(s.val + 1)) := by
  have hgeo : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)
  have hfull : Summable (fun n : ℕ => q^(n + 1)) := by
    simpa only [pow_succ] using hgeo.mul_right q
  exact hfull.subtype (· ∈ S)
end BalanceSpecification
