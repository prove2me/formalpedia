-- Prove2me | solution 1 for BalanceSpecification.FiveSymbol.shift_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:47:15.743018+00:00
-- url     : https://prove2.me/submissions/3be3b3e7-a0a4-434c-ab1c-97ed0d7a7c42

module
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Mathlib.Tactic
public import Definitions.hex_2e.hex_c0.Def_BalanceSpecificaton_FiveSymbolBalance
public import Theorems.hex_34.hex_6f.Thm_BalanceSpecification_FiveSymbol_mem_language_iff_avoids
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_dd.hex_95.Thm_BalanceSpecification_nil_mem_language_iff
public import Theorems.hex_a1.hex_19.Thm_BalanceSpecification_shortlexWord_zero
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.shortlexWord_zero
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol
namespace BalanceSpecification.FiveSymbol
theorem _root_.solution : shift.carrier.Nonempty := by
  apply nil_mem_language_iff.mp
  apply (mem_language_iff_avoids []).mpr
  intro j _ h
  have H := h.length_le
  have hp := forbiddenWord_length_pos j
  simp only [List.length_nil] at H
  omega
end BalanceSpecification.FiveSymbol
