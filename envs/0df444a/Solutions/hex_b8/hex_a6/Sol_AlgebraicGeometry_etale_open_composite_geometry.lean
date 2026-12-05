-- Prove2me | solution 1 for AlgebraicGeometry.etale_open_composite_geometry
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:27.923472+00:00
-- url     : https://prove2.me/submissions/2f8a77c3-dc8d-47ce-b192-0b3456b0755d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.etale_open_composite_geometry`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace HLGeometry

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem etaleFieldReduced
    {K B : Type u} [inst1 : Field K] [inst2 : CommRing B] [inst3 : Algebra K B] [inst4 : Algebra.Etale K B] :
    IsReduced B := by
  haveI inst19 : Algebra.FormallyUnramified K B :=
    ((Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth).mp
      Algebra.Etale.formallyEtale).1
  haveI inst20 : Algebra.EssFiniteType K B := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K B

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem etaleDomainReduced
    {R B : Type u} [inst5 : CommRing R] [inst6 : IsDomain R] [inst7 : CommRing B] [inst8 : Algebra R B] [inst9 : Algebra.Etale R B] :
    IsReduced B := by
  let K := FractionRing R
  haveI inst21 : Algebra.Etale K (TensorProduct R K B) := inferInstance
  haveI inst22 : IsReduced (TensorProduct R K B) := etaleFieldReduced (K := K)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R K B) := by
    have hRK : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
    have hrT : Function.Injective (LinearMap.rTensor B (Algebra.linearMap R K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap R K) hRK
    intro b₁ b₂ hb
    have key : ∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[R] _) b
        = LinearMap.rTensor B (Algebra.linearMap R K) (1 ⊗ₜ[R] b) := by
      intro b
      simp only [Algebra.TensorProduct.includeRight_apply, LinearMap.rTensor_tmul,
        Algebra.linearMap_apply, map_one]
    rw [key, key] at hb
    simpa using congrArg (TensorProduct.lid R B) (hrT hb)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R K B) hinj

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem smoothFieldReduced
    {K A : Type u} [inst10 : Field K] [inst11 : CommRing A] [inst12 : Algebra K A] [inst13 : Algebra.Smooth K A] :
    IsReduced A := by
  haveI hfp : Algebra.FinitePresentation K A := Algebra.Smooth.finitePresentation
  constructor
  intro a ha

  set J : Ideal A := (Ideal.span {a}).annihilator with hJ
  suffices h1 : (1 : A) ∈ J by
    have := (Submodule.mem_annihilator_span_singleton a 1).mp h1
    simpa using this
  by_contra h1
  have hJne : J ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal J hJne
  haveI inst23 : m.IsPrime := hm.isPrime
  have hsa : Algebra.IsSmoothAt K m := by
    have : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus K A := by
      rw [(Algebra.smoothLocus_eq_univ_iff).mpr Algebra.Smooth.formallySmooth]; trivial
    exact this
  haveI inst24 := hsa
  obtain ⟨f, hfm, n, _, hST, hse⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (S := A) (p := m)
  haveI inst25 : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away f) := inferInstance
  haveI hAf : IsReduced (Localization.Away f) :=
    etaleDomainReduced (R := MvPolynomial (Fin n) K)
  have hzero : algebraMap A (Localization.Away f) a = 0 :=
    (ha.map (algebraMap A (Localization.Away f))).eq_zero
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).mp hzero
  have hfk : f ^ k ∈ J := by
    rw [hJ, Submodule.mem_annihilator_span_singleton]
    rw [smul_eq_mul, hk]
  exact hfm (hm.isPrime.mem_of_pow_mem k (hsub hfk))

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem ringHomSmoothAppTop {K : Type u} [inst14 : Field K] {X : Scheme.{u}}
    [inst15 : IsAffine X] (g : X ⟶ Spec (CommRingCat.of K)) [inst16 : Smooth g] :
    RingHom.Smooth ((g.appTop).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)) := by
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      ((Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective))
    (HasRingHomProperty.appTop (P := @Smooth) g ‹Smooth g›)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem schemeSmoothFieldReduced
    {K : Type u} [inst17 : Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) [inst18 : Smooth sX] :
    IsReduced X := by
  haveI inst26 : ∀ i, IsReduced (X.affineCover.X i) := fun i => by
    let U := X.affineCover.X i
    let g : U ⟶ Spec (CommRingCat.of K) := X.affineCover.f i ≫ sX
    haveI inst27 : IsAffine U := inferInstance
    haveI inst28 : Smooth g := inferInstance
    have hψ := ringHomSmoothAppTop g
    letI inst29 : Algebra K Γ(U, ⊤) :=
      ((g.appTop).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    haveI hsm : Algebra.Smooth K Γ(U, ⊤) := hψ
    haveI inst30 : _root_.IsReduced ↑Γ(U, ⊤) := smoothFieldReduced (K := K)
    exact isReduced_of_isAffine_isReduced U
  exact IsReduced.of_openCover X X.affineCover

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

private theorem locallyQuasiFiniteOfEtale {A B : Scheme.{u}}
    (f : A ⟶ B) [hf : Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV hVU
  have hphi := f.etale_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  exact inferInstanceAs (Algebra.QuasiFinite Γ(B, U) Γ(A, V))

end HLGeometry

open HLGeometry

/-- Properties of an étale map followed by an open immersion -/
theorem _root_.solution
    {K : Type u} [hK : Field K] {W U X : Scheme.{u}}
    (e : W ⟶ U) (j : U ⟶ X) (s : W ⟶ Spec (.of K))
    [he : Etale e] [hj : IsOpenImmersion j]
    [hes : IsSeparated e] [heq : QuasiCompact e] [hjq : QuasiCompact j]
    [hs : Smooth s] :
    Etale (e ≫ j) ∧ IsSeparated (e ≫ j) ∧
      LocallyOfFiniteType (e ≫ j) ∧ QuasiCompact (e ≫ j) ∧
      LocallyQuasiFinite (e ≫ j) ∧ IsReduced W := by
  letI hcomp : Etale (e ≫ j) := inferInstance
  letI hqf : LocallyQuasiFinite (e ≫ j) := locallyQuasiFiniteOfEtale (e ≫ j)
  exact ⟨hcomp, inferInstance, inferInstance, inferInstance, hqf,
    schemeSmoothFieldReduced s⟩

end
