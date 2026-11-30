-- Prove2me | solution 1 for PushoutAlternative.isPushout_alternative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:06.079479+00:00
-- url     : https://prove2.me/submissions/57229de6-d6b9-4d06-a35f-5e6cdeb57e1d

import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative

set_option autoImplicit true
universe u
open CategoryTheory
open PushoutAlternative
variable {X X₁ X₂ X₀ : Cat.{u, u}} {i₁: X₀ ⟶ X₁} {i₂ : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂: X₂ ⟶ X}
namespace PushoutAlternative
theorem _root_.solution (h_comm : i₁ ≫ j₁ = i₂ ≫ j₂)
  (h_uniq : ∀ (C : Cat.{u, u}) (F₁ : X₁ ⟶ C) (F₂ : X₂ ⟶ C) (_ : i₁ ≫ F₁ = i₂ ≫ F₂),
      ∃! (F : X ⟶ C), j₁ ≫ F = F₁ ∧ j₂ ≫ F = F₂) :
    IsPushout i₁ i₂ j₁ j₂ := by

  let w : CommSq i₁ i₂ j₁ j₂ := { w := h_comm }
  have : ∀ (s : Limits.Cocone (Limits.span i₁ i₂)),
    i₁ ≫ Limits.PushoutCocone.inl s = i₂ ≫ Limits.PushoutCocone.inr s := Limits.PushoutCocone.condition

  let desc : ∀ (s : Limits.PushoutCocone i₁ i₂), X ⟶ s.pt := fun s => Classical.choose (h_uniq s.pt _ _ (this s))
  have fac_left : ∀ (s : Limits.PushoutCocone i₁ i₂), j₁ ≫ desc s = s.inl := fun s => (Classical.choose_spec (h_uniq s.pt _ _ (this s))).1.1
  have fac_right : ∀ (s : Limits.PushoutCocone i₁ i₂), j₂ ≫ desc s = s.inr := fun s => (Classical.choose_spec (h_uniq s.pt _ _ (this s))).1.2
  have uniq : ∀ (s : Limits.PushoutCocone i₁ i₂) (m : X ⟶ s.pt) (_ : ∀ j : Limits.WalkingSpan, w.cocone.ι.app j ≫ m = s.ι.app j), m = desc s := by
    rintro s m h
    apply (Classical.choose_spec (h_uniq s.pt _ _ (this s))).right
    exact ⟨h Limits.WalkingCospan.left, h Limits.WalkingCospan.right⟩

  exact IsPushout.of_isColimit' w (Limits.PushoutCocone.isColimitAux _ desc fac_left fac_right uniq)
end PushoutAlternative
