-- Prove2me | solution 1 for WeilConjectures.Etale.isPullback_sectionCoverMap_of_restrict_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:02.57821+00:00
-- url     : https://prove2.me/submissions/cd0e8ea2-9b38-49b5-b467-9ce588eecb4d

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isPullback_sectionCoverMap_of_restrict_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- An affine morphism over a Hartogs open is a base change of its section scheme -/
theorem _root_.solution {R : Type} [CommRing R]
    (U : (Spec (.of R)).Opens) (hUc : IsCompact (U : Set (Spec (.of R))))
    (hU : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op))
    {V' : Scheme.{0}} (π : V' ⟶ U.toScheme) [IsAffineHom π] :
    IsPullback V'.toSpecΓ π (sectionCoverMap (π ≫ U.ι)) U.ι := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  haveI : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion U.ι
  have H := Scheme.isPullback_toSpecΓ_toSpecΓ π
  let ρ : CommRingCat.of R ⟶ Γ(U.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.ι.appTop
  have hρtop : ρ ≫ U.topIso.hom = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    simp only [ρ, Category.assoc, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom,
      ← Functor.map_comp]
    rfl
  have hρ : IsIso ρ := by
    have hb : Function.Bijective ρ := by
      have h1 : Function.Bijective (ρ ≫ U.topIso.hom) := hρtop ▸ hU
      have h2 : ρ = (ρ ≫ U.topIso.hom) ≫ U.topIso.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have e2 : ⇑(ConcreteCategory.hom ((ρ ≫ U.topIso.hom) ≫ U.topIso.inv)) =
          ⇑(ConcreteCategory.hom U.topIso.inv) ∘ ⇑(ConcreteCategory.hom (ρ ≫ U.topIso.hom)) :=
        funext fun x ↦ CategoryTheory.comp_apply _ _ x
      rw [h2, e2]
      exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).comp h1
    exact (ConcreteCategory.isIso_iff_bijective ρ).2 hb
  let κ : Spec Γ(U.toScheme, ⊤) ⟶ Spec (.of R) := Spec.map ρ
  have hκU : U.toScheme.toSpecΓ ≫ κ = U.ι := by
    simp only [κ, ρ, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hκV : Spec.map π.appTop ≫ κ = sectionCoverMap (π ≫ U.ι) := by
    simp only [κ, ρ, sectionCoverMap, sectionRingMap, CommRingCat.ofHom_hom,
      Scheme.Hom.comp_appTop, ← Spec.map_comp, Category.assoc]
  have H' : IsPullback π V'.toSpecΓ U.ι (sectionCoverMap (π ≫ U.ι)) :=
    H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso κ) (by simp) (by simp)
      (by simpa using hκU) (by simpa using hκV)
  exact H'.flip

end WeilConjectures.Etale
end

end
