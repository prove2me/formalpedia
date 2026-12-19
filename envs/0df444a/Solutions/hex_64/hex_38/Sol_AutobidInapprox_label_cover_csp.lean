-- Prove2me | solution 1 for AutobidInapprox.label_cover_csp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:51:21.191508+00:00
-- url     : https://prove2.me/submissions/d20ce726-009c-44e6-b851-1504fa4bec5f

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover

open AutobidInapprox

theorem solution (L : LabelCover) :
    (∀ (ℓ₁ : Fin L.a → Fin L.s) (ℓ₂ : Fin L.b → Fin L.s),
      (Finset.univ.filter (fun e => ∃ σ, ℓ₁ (L.edge e).1 = σ ∧
        ℓ₂ (L.edge e).2 = L.proj e σ)).card = L.numSat ℓ₁ ℓ₂) ∧
    (∀ (z₁ : Fin L.a → Fin L.s → Prop) (z₂ : Fin L.b → Fin L.s → Prop),
      (∀ u, ∃! σ, z₁ u σ) → (∀ v, ∃! σ, z₂ v σ) →
      ∃ (ℓ₁ : Fin L.a → Fin L.s) (ℓ₂ : Fin L.b → Fin L.s),
        (∀ u σ, z₁ u σ ↔ ℓ₁ u = σ) ∧ (∀ v σ, z₂ v σ ↔ ℓ₂ v = σ)) := by
  refine ⟨fun ℓ₁ ℓ₂ => ?_, fun z₁ z₂ h₁ h₂ => ?_⟩
  · unfold LabelCover.numSat
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl, h⟩; exact h.symm
    · intro h; exact ⟨_, rfl, h.symm⟩
  · choose ℓ₁ hℓ₁ hu₁ using h₁
    choose ℓ₂ hℓ₂ hu₂ using h₂
    refine ⟨ℓ₁, ℓ₂, fun u σ => ⟨fun h => (hu₁ u σ h).symm, fun h => h ▸ hℓ₁ u⟩,
      fun v σ => ⟨fun h => (hu₂ v σ h).symm, fun h => h ▸ hℓ₂ v⟩⟩
