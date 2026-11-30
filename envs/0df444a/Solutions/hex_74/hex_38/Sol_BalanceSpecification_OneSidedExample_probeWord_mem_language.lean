-- Prove2me | solution 1 for BalanceSpecification.OneSidedExample.probeWord_mem_language
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:50:15.461482+00:00
-- url     : https://prove2.me/submissions/59d925e5-0cfd-4978-9b02-ff964e3ad6dc

module
public import Definitions.hex_b1.hex_26.Def_BalanceSpecificaton_OneSidedGraphLanguage
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_a1.hex_ca.Def_BalanceSpecificaton_Entropy
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic
public import Definitions.hex_08.hex_dc.Def_BalanceSpecificaton_OneSidedBounds
public import Theorems.hex_21.hex_ac.Thm_BalanceSpecification_OneSidedExample_generator_mem_language
public import Theorems.hex_86.hex_c2.Thm_BalanceSpecification_OneSidedExample_length_runWord
public import Theorems.hex_89.hex_4f.Thm_BalanceSpecification_OneSidedExample_paired_mem_code
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_f3.hex_3e.Thm_BalanceSpecification_language_factorial
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_6e.hex_a6.Thm_BalanceSpecification_nil_mem_generatedWords
public import Theorems.hex_cd.hex_e3.Thm_BalanceSpecification_periodicConfiguration_shift
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.OneSidedExample.length_runWord
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.nil_mem_generatedWords
attribute [local simp] BalanceSpecification.periodicConfiguration_shift
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped Topology
open BalanceSpecification BalanceSpecification.OneSidedExample
namespace BalanceSpecification.OneSidedExample
theorem _root_.solution (n : ℕ) : probeWord n ∈ language shift := by
  have hgen := generator_mem_language (paired_mem_code (n := n + 1) (by omega))
  apply language_factorial shift (v := List.replicate (n + 1) a ++ List.replicate (n + 1) b)
    _ hgen
  refine ⟨List.replicate n a, [], ?_⟩
  simp only [List.append_nil, probeWord, List.replicate_succ', List.append_assoc,
    List.singleton_append]
end BalanceSpecification.OneSidedExample
