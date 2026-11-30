-- Prove2me | solution 1 for NUS.exists_fiberwise_derangement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:14:49.00067+00:00
-- url     : https://prove2.me/submissions/427d92a4-c666-4757-8104-e5dbea370fb3

import Mathlib
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Theorems.hex_62.hex_e7.Thm_NUS_exists_derangement

set_option autoImplicit false
open NUS
namespace NUS
theorem _root_.solution {α β : Type*} [Fintype α] [DecidableEq α]
    (f : α → β) (h : ∀ x, ∃ y, y ≠ x ∧ f y = f x) :
    ∃ π : Equiv.Perm α, (∀ x, f (π x) = f x) ∧ ∀ x, π x ≠ x := by
  classical
  have hfib : ∀ b : β, ∃ δ : Equiv.Perm {y // f y = b}, ∀ z, δ z ≠ z := by
    intro b
    rcases isEmpty_or_nonempty {y // f y = b} with hE | hN
    · exact ⟨Equiv.refl _, fun z => (hE.false z).elim⟩
    · obtain ⟨⟨x, hx⟩⟩ := hN
      obtain ⟨y, hyx, hyf⟩ := h x
      have hcard : 2 ≤ Fintype.card {y // f y = b} := by
        haveI : Nontrivial {y // f y = b} :=
          ⟨⟨⟨y, hyf.trans hx⟩, ⟨x, hx⟩, by simpa using hyx⟩⟩
        exact Fintype.one_lt_card
      exact exists_derangement _ hcard
  choose δ hδ using hfib
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight δ).trans (Equiv.sigmaFiberEquiv f)), fun x => ?_, fun x hx => ?_⟩
  · exact (δ (f x) ⟨x, rfl⟩).2
  · exact hδ (f x) ⟨x, rfl⟩ (Subtype.ext hx)
end NUS
