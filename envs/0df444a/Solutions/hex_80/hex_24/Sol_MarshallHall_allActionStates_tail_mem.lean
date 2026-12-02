-- Prove2me | solution 1 for MarshallHall.allActionStates_tail_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:09.364074+00:00
-- url     : https://prove2.me/submissions/2fbba749-15d1-4c25-acce-21d9ad43531b

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_6d.hex_ed.Thm_MarshallHall_actionStates_subset_allActionStates
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
attribute [local simp] MarshallHall.rightMulEquiv_mk


attribute [local simp] MarshallHall.wordValue_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution (w u : List (α × Bool))
    (hu : u ∈ List.tails w) :
    ∀ x ∈ actionStates u, x ∈ allActionStates w := by
  induction w with
  | nil =>
      simp only [List.tails, List.mem_cons, List.not_mem_nil, or_false] at hu
      subst u
      exact actionStates_subset_allActionStates []
  | cons y w ih =>
      simp only [List.tails, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact actionStates_subset_allActionStates (y :: w)
      · exact fun x hx => by
          exact Finset.mem_union_left _ (ih hu x hx)
end MarshallHall
