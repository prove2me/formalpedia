-- Prove2me | solution 1 for MarshallHall.exists_wordValue_of_mem_actionStates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:44.189853+00:00
-- url     : https://prove2.me/submissions/28b6cb35-442e-4971-8ffa-101afed66468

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
theorem _root_.solution (u : List (α × Bool))
    {x : FreeGroup α} (hx : x ∈ actionStates u) :
    ∃ v ∈ List.tails u, x = wordValue v := by
  induction u with
  | nil =>
      refine ⟨[], ?_, ?_⟩
      · simp [List.tails]
      · simpa [actionStates, wordValue] using hx
  | cons y u ih =>
      simp only [actionStates_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · obtain ⟨v, hv, hvx⟩ := ih hx
        refine ⟨v, ?_, hvx⟩
        simp only [List.tails, List.mem_cons]
        exact Or.inr hv
      · refine ⟨y :: u, ?_, ?_⟩
        · simp [List.tails]
        · simpa [wordValue] using hx
end MarshallHall
