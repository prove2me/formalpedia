-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_third_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:11.38583+00:00
-- url     : https://prove2.me/submissions/3283f9ba-9f75-4e95-bf4f-64d591f63dc0

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (α β γ δ : Bool) (S₂ : Finset (Fin 4 → Bool))
    (h01 : ∃ y : Fin 4 → Bool, ((y 0 ^^ y 1) = α ∧ (y 2 ^^ y 3) = β) ∧
      ((y 0 ^^ y 2) = γ ∧ (y 1 ^^ y 3) = δ))
    (hsub : ∀ x ∈ S₂, ((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∨
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ))
    (hdisj : ∀ x ∈ S₂, ¬ (((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∧
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ)))
    (hcard : S₂.card = 4) :
    S₂ = univ.filter (fun x : Fin 4 → Bool => (x 0 ^^ x 3) = !(α ^^ δ) ∧ (x 1 ^^ x 2) = !(α ^^ γ)) ∧
    (univ.filter (fun x : Fin 4 → Bool => ((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∧
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ))).card = 2 := by
  obtain ⟨y, hy⟩ := h01
  -- the four offsets are compatible
  have hδ : δ = (α ^^ β ^^ γ) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    subst h1 h2 h3 h4
    generalize y 0 = a, y 1 = b, y 2 = c, y 3 = d
    revert a b c d; decide
  subst hδ
  -- pointwise: a point in exactly one of the two cosets lies on the third coset
  have hpt : ∀ α β γ a b c d : Bool,
      (((a ^^ b) = α ∧ (c ^^ d) = β) ∨ ((a ^^ c) = γ ∧ (b ^^ d) = (α ^^ β ^^ γ))) →
      ¬ (((a ^^ b) = α ∧ (c ^^ d) = β) ∧ ((a ^^ c) = γ ∧ (b ^^ d) = (α ^^ β ^^ γ))) →
      (a ^^ d) = !(α ^^ (α ^^ β ^^ γ)) ∧ (b ^^ c) = !(α ^^ γ) := by
    decide
  have hI : ∀ α β γ : Bool,
      (univ.filter (fun x : Fin 4 → Bool => ((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∧
        ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = (α ^^ β ^^ γ)))).card = 2 := by
    decide
  have hT : ∀ e f : Bool,
      (univ.filter (fun x : Fin 4 → Bool => (x 0 ^^ x 3) = e ∧ (x 1 ^^ x 2) = f)).card = 4 := by
    decide
  refine ⟨?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [mem_filter]
      exact ⟨mem_univ _, hpt α β γ (x 0) (x 1) (x 2) (x 3) (hsub x hx) (hdisj x hx)⟩
    · rw [hT, hcard]
  · exact hI α β γ
