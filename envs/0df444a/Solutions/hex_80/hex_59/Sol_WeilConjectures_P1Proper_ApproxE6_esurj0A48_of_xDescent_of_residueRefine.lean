-- Prove2me | solution 1 for WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:11.653213+00:00
-- url     : https://prove2.me/submissions/ba7f731d-db09-4e3c-89f3-5cc970c1cedf

import Mathlib
import Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

section Refine

/-- Descent with residue refinement gives the extension property -/
theorem _root_.solution {A : Type u} [CommRing A] [IsLocalRing A]
    (𝒞 : ∀ (A' : Type u) [CommRing A'] [IsLocalRing A'], Prop)
    (h𝒞 : ∀ (A' : Type u) [CommRing A'] [IsLocalRing A'], 𝒞 A' →
      ESurj0A48 A' ∧ IsNoetherianRing A')
    (hX : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
      ∃ (A' : Type u) (_ : CommRing A') (_ : IsLocalRing A') (_ : 𝒞 A') (φ : A' →+* A)
        (_ : IsLocalHom φ),
        (∀ (C : Type u) [CommRing C] [Algebra (ResidueField A') C]
          [Algebra.FiniteType (ResidueField A') C] (τ : C →+* ResidueField A),
          τ.comp (algebraMap (ResidueField A') C) = ResidueField.map φ →
          ∃ (A₂ : Type u) (_ : CommRing A₂) (_ : IsLocalRing A₂) (_ : 𝒞 A₂) (ψ : A' →+* A₂)
            (_ : IsLocalHom ψ) (φ₂ : A₂ →+* A) (_ : IsLocalHom φ₂), φ₂.comp ψ = φ ∧
            ∃ σ : C →+* ResidueField A₂, σ.comp (algebraMap (ResidueField A') C) =
              ResidueField.map ψ ∧ (ResidueField.map φ₂).comp σ = τ) ∧
        ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of A')) (_ : IsProper f')
          (a : X ⟶ X'), IsPullback a f f' (Spec.map (CommRingCat.ofHom φ))) :
    ESurj0A48 A := by
  refine esurj0A48_of_forall_descent fun X f hf U₀ q₀ hq₀f hq₀e ↦ ?_
  obtain ⟨A', _, _, hA', φ, _, hR, X', f', hf', a, sqa⟩ := hX X f hf
  have := (h𝒞 A' hA').2
  obtain ⟨C, _, _, hCft, τ, Y, pY, sY, hY, ρ, U_C, gC, π, hρp, hρs, hgf, hge, sqπ⟩ :=
    exists_fibre_descent φ sqa q₀
  let _ : Algebra (ResidueField A') (ResidueField A) := (ResidueField.map φ).toAlgebra
  obtain ⟨A₂, _, _, hA₂, ψ, _, φ₂, _, hψφ, σ, hσ, hστ⟩ :=
    hR C τ.toRingHom τ.comp_algebraMap

  let X₂ := pullback f' (Spec.map (CommRingCat.ofHom ψ))
  let f₂ : X₂ ⟶ _ := pullback.snd f' (Spec.map (CommRingCat.ofHom ψ))
  have hf₂ : IsProper f₂ := MorphismProperty.pullback_snd _ _ hf'
  have hφ : Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom φ₂) ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [specMap_comp_specMap, hψφ]
  have ha₂ : a ≫ f' = (f ≫ Spec.map (CommRingCat.ofHom φ₂)) ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [sqa.w, hφ, Category.assoc]
  let a₂ : X ⟶ X₂ := pullback.lift a (f ≫ Spec.map (CommRingCat.ofHom φ₂)) ha₂
  have sqa₂ : IsPullback a₂ f f₂ (Spec.map (CommRingCat.ofHom φ₂)) :=
    IsPullback.of_right (by rw [pullback.lift_fst, ← hφ]; exact sqa) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f' (Spec.map (CommRingCat.ofHom ψ)))

  have hμ : fibreHom ψ f₂ f' (pullback.fst _ _) pullback.condition ≫ pullback.snd f' (ικ A') =
      (pullback.snd f₂ (ικ A₂) ≫ Spec.map (CommRingCat.ofHom σ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A') C)) := by
    rw [fibreHom, pullback.lift_snd, Category.assoc, specMap_comp_specMap, hσ]
  obtain ⟨μ, hμp, hμs⟩ : ∃ μ : fibre f₂ ⟶ Y,
      μ ≫ pY = fibreHom ψ f₂ f' (pullback.fst _ _) pullback.condition ∧
      μ ≫ sY = pullback.snd f₂ (ικ A₂) ≫ Spec.map (CommRingCat.ofHom σ) :=
    ⟨hY.lift _ _ hμ, hY.lift_fst _ _ _, hY.lift_snd _ _ _⟩

  have hcomp : fibreHom φ₂ f f₂ a₂ sqa₂.w ≫ μ = ρ := by
    apply hY.hom_ext
    · rw [Category.assoc, hμp, hρp, fibreHom_comp ψ φ₂ f f₂ f' a₂ (pullback.fst _ _) sqa₂.w
        pullback.condition (by rw [pullback.lift_fst, sqa.w, hψφ])]
      congr 1
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hμs, hρs, ← Category.assoc, fibreHom, pullback.lift_snd, Category.assoc,
        specMap_comp_specMap, hστ]
  have sqU : IsPullback (pullback.fst gC μ) (pullback.snd gC μ) gC μ :=
    IsPullback.of_hasPullback gC μ
  have hl : π ≫ gC = (q₀ ≫ fibreHom φ₂ f f₂ a₂ sqa₂.w) ≫ μ := by
    rw [sqπ.w, Category.assoc, hcomp]
  refine ⟨A₂, _, _, φ₂, inferInstance, (h𝒞 A₂ hA₂).1, X₂, f₂, hf₂, a₂, sqa₂, pullback gC μ,
    pullback.snd gC μ, inferInstance, inferInstance, pullback.lift π _ hl, ?_⟩
  exact IsPullback.of_right (by rw [pullback.lift_fst, hcomp]; exact sqπ)
    (pullback.lift_snd _ _ _) sqU

end Refine

end WeilConjectures.P1Proper.ApproxE6
end

end
