-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.steinEtale_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:32.231579+00:00
-- url     : https://prove2.me/submissions/010a5c45-3597-4e8a-a984-33143ae11e6c

import Mathlib
import Definitions.hex_21.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalStein
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing
import Theorems.hex_11.hex_18.Thm_AlgebraicGeometry_geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.steinEtale_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

/-- Stein factorization of a proper smooth scheme with étale global sections -/
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] {X : Scheme.{0}} (h : X ⟶ Spec (.of R))
    [IsProper h] [Smooth h] [IsIntegral X]
    (hΓ : letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom.toAlgebra
      Algebra.Etale R Γ(X, ⊤)) :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R R''), Module.Finite R R'' ∧
      Algebra.Etale R R'' ∧ ∃ h'' : X ⟶ Spec (.of R''),
        h'' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'')) = h ∧ GeometricallyConnected h'' := by
  let φ : CommRingCat.of R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop
  let _ : Algebra R Γ(X, ⊤) := φ.hom.toAlgebra
  have het : Algebra.Etale R Γ(X, ⊤) := hΓ
  have hfin : Module.Finite R Γ(X, ⊤) := by
    have h1 := finite_appTop_of_isProper_of_isNoetherianRing h
    have h2 : (Scheme.ΓSpecIso (.of R)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  have hfac : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) = h := by
    change X.toSpecΓ ≫ Spec.map φ = h
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  refine ⟨Γ(X, ⊤), inferInstance, inferInstance, hfin, het, X.toSpecΓ, hfac, ?_⟩

  have : IsNoetherianRing Γ(X, ⊤) := Algebra.FiniteType.isNoetherianRing R Γ(X, ⊤)
  have : IsIntegrallyClosed Γ(X, ⊤) := IsIntegrallyClosed.of_localization_maximal
    fun p _ _ ↦ (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R
      Γ(X, ⊤) p (Localization.AtPrime p)).2

  let g : Spec (.of Γ(X, ⊤)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤)))
  have : Etale g := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
    exact RingHom.etale_algebraMap.mpr het
  have : IsProper (X.toSpecΓ ≫ g) := hfac ▸ inferInstance
  have : IsProper (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤))) := IsProper.of_comp _ g
  have : Smooth (X.toSpecΓ ≫ g) := hfac ▸ inferInstance
  have : Smooth (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤))) := smooth_of_comp_etale _ g
  have : Flat (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤))) := inferInstance

  let L := FractionRing Γ(X, ⊤)
  have hiso : IsIso ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).inv ≫
      (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤))).appTop) := by
    rw [Scheme.toSpecΓ_appTop]
    change IsIso ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom)
    rw [Iso.inv_hom_id]
    infer_instance
  have : GeometricallyConnected
      (pullback.snd (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)))) :=
    geometricallyConnected_generic Γ(X, ⊤) X.toSpecΓ hiso L
  have : GeometricallyReduced
      (pullback.snd (X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)))) :=
    geometricallyReduced_of_smooth _
  exact geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd
    L X.toSpecΓ

end WeilConjectures.TraceFormula.Finiteness
end

end
