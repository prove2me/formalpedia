-- Prove2me | solution 1 for MarshallHall.actionStates_subset_allActionStates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:42.881612+00:00
-- url     : https://prove2.me/submissions/7e755369-9a45-4ffb-af07-02113f7ed8c3

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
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
theorem _root_.solution (w : List (α × Bool)) :
    ∀ x ∈ actionStates w, x ∈ allActionStates w := by
  induction w with
  | nil =>
      intro x hx
      simpa [allActionStates] using hx
  | cons y w ih =>
      intro x hx
      simp only [actionStates_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact Finset.mem_union_left _ (ih x hx)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (by
          simp only [actionStates_cons, List.mem_append, List.mem_singleton]
          exact Or.inr hx))
end MarshallHall
