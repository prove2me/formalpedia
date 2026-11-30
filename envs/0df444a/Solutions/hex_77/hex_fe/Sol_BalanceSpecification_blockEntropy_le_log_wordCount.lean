-- Prove2me | solution 1 for BalanceSpecification.blockEntropy_le_log_wordCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:09:38.836938+00:00
-- url     : https://prove2.me/submissions/149ef7f8-0aac-427c-ad84-53ee97358c90

module
public import Definitions.hex_a5.hex_34.Def_BalanceSpecificaton_Measures
public import Definitions.hex_67.hex_5c.Def_BalanceSpecificaton_EntropyAlgebra
public import Mathlib.Tactic
public import Definitions.hex_62.hex_b2.Def_BalanceSpecificaton_BlockEntropy
public import Theorems.hex_cb.hex_c4.Thm_BalanceSpecification_FiniteEntropy_shannon_le_log_card
public import Theorems.hex_00.hex_76.Thm_BalanceSpecification_cylinder_nil
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.cylinder_nil
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open MeasureTheory Filter
open scoped Topology
variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {X : ShiftSpace A}
namespace BalanceSpecification
theorem _root_.solution (μ : ProbabilityMeasure X.carrier) (n : ℕ) :
    blockEntropy μ n ≤ Real.log (wordCount (language X) n) := by
  rw [blockEntropy_eq_shannon]
  have h := FiniteEntropy.shannon_le_log_card
    (p := blockDistribution μ n) (fun _ => measureReal_nonneg) (blockDistribution_sum μ n)
  simpa only [Fintype.card_coe, wordCount] using h
end BalanceSpecification
