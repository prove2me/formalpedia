-- Prove2me | solution 1 for BalanceSpecification.FiveSymbol.markerRight_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:44:57.363663+00:00
-- url     : https://prove2.me/submissions/5501919a-949c-4b5d-aa2e-34fb27e72690

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a1.hex_19.Thm_BalanceSpecification_shortlexWord_zero
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.shortlexWord_zero



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol
namespace BalanceSpecification.FiveSymbol
theorem _root_.solution (j : ℕ) {i : ℕ} (hi : i < markerLength j) :
    (markerRight j)[i + 1]'((length_markerRight j).symm ▸ Nat.lt_succ_of_lt (Nat.succ_lt_succ hi)) = 1 := by
  simp only [markerRight, List.cons_append, List.nil_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (as := List.replicate (markerLength j) (1 : Alphabet))
    (by simpa only [List.length_replicate] using hi)]
  exact List.getElem_replicate _
end BalanceSpecification.FiveSymbol
