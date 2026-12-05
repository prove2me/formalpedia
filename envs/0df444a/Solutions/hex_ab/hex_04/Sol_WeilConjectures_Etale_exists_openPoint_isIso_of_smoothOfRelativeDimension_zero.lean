-- Prove2me | solution 1 for WeilConjectures.Etale.exists_openPoint_isIso_of_smoothOfRelativeDimension_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:22.731162+00:00
-- url     : https://prove2.me/submissions/a9b880aa-054b-4594-a9c6-9af94768402c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_openPoint_isIso_of_smoothOfRelativeDimension_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

private theorem zd_lqf {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have := f.etale_appLE U.2 V.2 e
  algebraize [(f.appLE U V e).hom]
  exact (inferInstance : Algebra.QuasiFinite Γ(Spec (.of K), U) Γ(X, V))

private theorem zd_iso {K : Type} [Field K] [IsAlgClosed K] {W : Scheme.{0}} [IsAffine W]
    [Subsingleton W] [Nonempty W] (g : W ⟶ Spec (.of K)) [Etale g] : IsIso g := by
  have hg : RingHom.Etale g.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  let φ : K →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom
  have hφ : φ.Etale := by
    refine RingHom.Etale.stableUnderComposition _ _ ?_ hg
    exact RingHom.Etale.of_bijective
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv).mp inferInstance)
  algebraize [φ]
  haveI : Subsingleton (PrimeSpectrum Γ(W, ⊤)) :=
    (Scheme.isoSpec W).inv.homeomorph.symm.toEquiv.subsingleton_congr.mp inferInstance
  haveI : Nonempty (PrimeSpectrum Γ(W, ⊤)) :=
    (Scheme.isoSpec W).hom.homeomorph.toEquiv.nonempty_congr.mp inferInstance
  haveI : Nontrivial Γ(W, ⊤) := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  haveI : Subsingleton (MaximalSpectrum Γ(W, ⊤)) :=
    MaximalSpectrum.toPrimeSpectrum_injective.subsingleton
  haveI : IsLocalRing Γ(W, ⊤) := .of_singleton_maximalSpectrum
  have hb : Function.Bijective φ :=
    Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing K Γ(W, ⊤)
  have : IsIso g.appTop := by
    have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hb
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of K)).inv _
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (arrowIsoSpecΓOfIsAffine g)).mpr
    (inferInstanceAs (IsIso (Spec.map g.appTop)))

/-- A scheme smooth of relative dimension zero over an algebraically closed field is locally isomorphic to the base -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 f] (x : X) :
    ∃ (W : Scheme.{0}) (ι : W ⟶ X) (_ : IsOpenImmersion ι), x ∈ Set.range ι.base ∧ IsIso (ι ≫ f) := by
  haveI : Etale f := (Etale.iff_smoothOfRelativeDimension_zero f).mpr inferInstance
  haveI : LocallyQuasiFinite f := zd_lqf f
  obtain ⟨u, hu, hux⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp (f.isDiscrete_preimage_singleton (f.base x)) x rfl
  have hpre : f.base ⁻¹' {f.base x} = Set.univ := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hpre, Set.inter_univ] at hux
  have hopen : IsOpen ({x} : Set X) := hux ▸ hu
  have hB : ∀ {U : X.Opens} {y : X}, y ∈ U → ∃ U' ∈ X.affineOpens, y ∈ U' ∧ U' ≤ U :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
  obtain ⟨V, hVaff, hxV, hVle⟩ := @hB ⟨{x}, hopen⟩ x (Set.mem_singleton x)
  haveI : IsAffine V := hVaff
  haveI : Subsingleton V := ⟨fun a b => Subtype.ext ((hVle a.2).trans (hVle b.2).symm)⟩
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, V.ι, inferInstance, ?_, zd_iso (V.ι ≫ f)⟩
  rw [Scheme.Opens.range_ι]
  exact hxV

end WeilConjectures.Etale
end

end
