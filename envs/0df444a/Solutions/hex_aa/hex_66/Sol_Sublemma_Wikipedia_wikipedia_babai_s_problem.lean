-- Prove2me | solution 1 for Sublemma.Wikipedia.wikipedia_babai_s_problem
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:51.599625+00:00
-- url     : https://prove2.me/submissions/8e313c7f-a881-4359-b322-71b3b41d2549

import Mathlib
import Definitions.hex_b5.hex_61.Def_Sublemma_Rem_wikipedia_babai_s_problem

set_option autoImplicit false

open Problem

/-! Use the isomorphism to identify the neighbors of zero and compare the four possible symmetric connection sets. -/

open Problem

private lemma shapes (S : Finset (Fin 5)) (h0 : 0 ∉ S) (h : symmetric S) :
    S = ∅ ∨ S = {1,4} ∨ S = {2,3} ∨ S = {1,2,3,4} := by
  have h4 : 1 ∈ S ↔ 4 ∈ S := h 1
  have h3 : 2 ∈ S ↔ 3 ∈ S := h 2
  by_cases ha : 1 ∈ S <;> by_cases hb : 2 ∈ S
  · right; right; right
    ext i; fin_cases i <;> simp_all
  · right; left
    ext i; fin_cases i <;> simp_all
  · right; right; left
    ext i; fin_cases i <;> simp_all
  · left
    ext i; fin_cases i <;> simp_all

private lemma multiplier_of_card (S T : Finset (Fin 5))
    (hs : 0 ∉ S) (ht : 0 ∉ T) (hS : symmetric S) (hT : symmetric T) :
    S.card = T.card → ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u*x ∈ T := by
  rcases shapes S hs hS with rfl | rfl | rfl | rfl <;>
    rcases shapes T ht hT with rfl | rfl | rfl | rfl <;> decide

theorem solution : ∀ (S T : Finset (Fin 5)) (hS : 0 ∉ S) (hT : 0 ∉ T) (sS : symmetric S) (sT : symmetric T) (f : Fin 5 ≃ Fin 5) (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T),
    ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  intro S T hs ht hS hT f hf
  let e := f.trans (Equiv.subRight (f 0))
  have hmem (x : Fin 5) : x ∈ S ↔ e x ∈ T := by simpa [e] using hf 0 x
  apply multiplier_of_card S T hs ht hS hT
  exact Finset.card_bij' (fun x _ => e x) (fun y _ => e.symm y)
    (fun x hx => (hmem x).mp hx)
    (fun y hy => (hmem _).mpr (by simpa using hy))
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y)
