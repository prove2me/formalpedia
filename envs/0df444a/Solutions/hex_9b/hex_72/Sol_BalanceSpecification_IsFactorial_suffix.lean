-- Prove2me | solution 1 for BalanceSpecification.IsFactorial.suffix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:36:37.260254+00:00
-- url     : https://prove2.me/submissions/107e8692-0f02-449c-8b32-31f9cb31d5e0

module
public import Definitions.hex_0c.hex_ef.Def_BalanceSpecificaton_Language
public import Definitions.hex_ba.hex_e2.Def_BalanceSpecificaton_Counting
public import Mathlib.Tactic
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset



set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification
variable {A : Type*} {L : Set (Word A)}
namespace BalanceSpecification
namespace IsFactorial
theorem _root_.solution (hL : IsFactorial L) {u v : Word A}
    (h : u ++ v ∈ L) : v ∈ L := by
  apply hL (u := v) (v := u ++ v) _ h
  exact ⟨u, [], by simp only [List.append_nil]⟩
end IsFactorial
end BalanceSpecification
