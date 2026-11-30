-- Prove2me | solution 1 for BalanceSpecification.block_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:29:13.866664+00:00
-- url     : https://prove2.me/submissions/acca76fa-d2c0-438f-bbaf-a9389aa85929

module
public import Definitions.hex_68.hex_27.Def_BalanceSpecificaton_Periodicity
public import Definitions.hex_35.hex_a4.Def_BalanceSpecificaton_TilingBounds
public import Mathlib.Tactic
public import Definitions.hex_16.hex_ce.Def_BalanceSpecificaton_ProductShift
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open Filter
open scoped Topology
variable {A B : Type*}
namespace BalanceSpecification
theorem _root_.solution (f : A → B) (x : Configuration A) (k : ℤ) (n : ℕ) :
    (block x k n).map f = block (fun i => f (x i)) k n := by
  simp only [block, List.map_ofFn, Function.comp_def]
end BalanceSpecification
