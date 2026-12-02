-- Prove2me | solution 1 for KKP.zero_pair_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:58:44.567151+00:00
-- url     : https://prove2.me/submissions/b0f6ca09-13fa-4e56-a625-fc1237bd73a9

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    ((Finset.univ : Finset (Fin 3 × Fin s)).filter fun x =>
      x.1 = 0 ∧ x.2.val = 0).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨(0, ⟨0, hs⟩), ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq, Prod.eta]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ (Fin.ext h₂)
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
end KKP
