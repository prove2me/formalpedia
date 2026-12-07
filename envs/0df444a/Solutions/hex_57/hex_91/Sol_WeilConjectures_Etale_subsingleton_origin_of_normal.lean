-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_origin_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:20.490636+00:00
-- url     : https://prove2.me/submissions/9607c508-ad41-412e-b5be-fc3dcf79defb

import Mathlib
import Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
import Theorems.hex_86.hex_fb.Thm_WeilConjectures_PoincareDuality_AcycLocal_isLocalRing_of_finite_domain
import Theorems.hex_49.hex_37.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange_spec
import Theorems.hex_2d.hex_37.Thm_WeilConjectures_Etale_exists_tHens_equiv_of_le_radical
import Theorems.hex_f6.hex_82.Thm_WeilConjectures_Etale_maximalIdeal_le_radical_map_of_isIntegral
import Theorems.hex_f4.hex_1b.Thm_WeilConjectures_Etale_subsingleton_H_of_ringRetract
import Theorems.hex_5c.hex_5e.Thm_WeilConjectures_Etale_subsingleton_H_tensor_of_ringEquiv
import Theorems.hex_18.hex_fe.Thm_HenselianLocalRing_of_moduleFinite_of_isLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_origin_of_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

set_option maxHeartbeats 400000 in

/-- Reduction to the normal case for the henselized affine line -/
theorem _root_.solution (n : ℕ) (Λ : Ab.{1}) (v : ℕ) (A₁ : Type) [CommRing A₁]
    [HenselianLocalRing A₁] [IsSepClosed (ResidueField A₁)] [IsNoetherianRing A₁] (K₁ : Type)
    [Field K₁] [IsSepClosed K₁] (t₁ : A₁ →+* K₁) (halg : IsAlgOver t₁) (hnA : IsUnit (n : A₁))
    (hNag : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra A₁ D] [Module.Finite A₁ D],
      FiniteNormalization D)
    (hN : NormalHHyp n Λ v) :
    letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
    Subsingleton (SmallEtaleCohomology (Spec (.of (THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁)))
      (const (Spec (.of (THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁))) Λ) v) := by
  classical
  haveI hp : (RingHom.ker t₁).IsPrime := RingHom.ker_isPrime t₁
  let A₀ := A₁ ⧸ RingHom.ker t₁
  let L := FractionRing A₀
  let S := integralClosure A₀ L
  haveI : Module.Finite A₁ A₀ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A₁ _).toLinearMap Ideal.Quotient.mk_surjective
  haveI hfin' : Module.Finite A₀ S := hNag A₀
  letI : Algebra A₁ S := ((algebraMap A₀ S).comp (Ideal.Quotient.mk (RingHom.ker t₁))).toAlgebra
  haveI : IsScalarTower A₁ A₀ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Module.Finite A₁ S := Module.Finite.trans A₀ S
  haveI : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension L
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite A₁ S
  haveI : IsLocalRing S := isLocalRing_of_finite_domain (A₁ := A₁)
  haveI : HenselianLocalRing S := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := A₁)
  haveI : Algebra.IsIntegral A₁ S := Algebra.IsIntegral.of_finite A₁ S
  have hcomapM : (maximalIdeal S).comap (algebraMap A₁ S) = maximalIdeal A₁ :=
    WeilConjectures.Etale.HenselPair.comap_eq_maximalIdeal (maximalIdeal S)
  haveI : IsSepClosed (ResidueField S) := by
    haveI : IsLocalHom (algebraMap A₁ S) :=
      ((IsLocalRing.local_hom_TFAE (algebraMap A₁ S)).out 0 4).mpr hcomapM
    haveI : Module.Finite (ResidueField A₁) (ResidueField S) := inferInstance
    haveI : Algebra.IsAlgebraic (ResidueField A₁) (ResidueField S) :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField A₁)

  let t₀ : A₀ →+* K₁ := RingHom.kerLift t₁
  have ht₀ : Function.Injective t₀ := RingHom.kerLift_injective t₁
  let tL : L →+* K₁ := IsFractionRing.lift ht₀
  let φ' : S →+* K₁ := tL.comp S.val.toRingHom
  have hφ' : Function.Injective φ' := tL.injective.comp Subtype.val_injective
  have ht₁ : ∀ x : A₁, φ' (algebraMap A₁ S x) = t₁ x := by
    intro x
    change tL (algebraMap A₀ L (Ideal.Quotient.mk _ x)) = t₁ x
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hcomp : φ'.comp (algebraMap A₁ S) = t₁ := RingHom.ext ht₁
  have halg' : IsAlgOver φ' := by
    intro y
    obtain ⟨c, hc, q, hqm, hq⟩ := halg y
    refine ⟨algebraMap A₁ S c, by rwa [ht₁], q.map (algebraMap A₁ S), hqm.map _, ?_⟩
    rw [ht₁, Polynomial.eval₂_map, hcomp]
    exact hq

  let I : Ideal S := (maximalIdeal A₁).map (algebraMap A₁ S)
  have hle : I ≤ maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap, hcomapM]
  obtain ⟨r, hr⟩ := exists_tHens_equiv_of_le_radical S I hle
    (maximalIdeal_le_radical_map_of_isIntegral A₁ S)
  have hnS : IsUnit (n : S) := by simpa using hnA.map (algebraMap A₁ S)
  have hNagS : letI := φ'.toAlgebra
      ∀ S'' : Subalgebra S K₁, Module.Finite S S'' → FiniteNormalization S'' := by
    letI := φ'.toAlgebra
    intro S'' hS''
    letI : Algebra A₁ S'' := ((algebraMap S S'').comp (algebraMap A₁ S)).toAlgebra
    haveI : IsScalarTower A₁ S S'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : Module.Finite A₁ S'' := Module.Finite.trans S S''
    exact hNag S''
  have hW'' := hN S K₁ φ' hφ' halg' hnS hNagS

  obtain ⟨e, he⟩ := tHens_baseChange_spec A₁ (maximalIdeal A₁) S
  letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
  letI := (tBase S I).toAlgebra; letI := φ'.toAlgebra
  let H₁ := THens A₁ (maximalIdeal A₁)
  let W₁ := H₁ ⊗[A₁] K₁
  let W' := THens S I ⊗[S] K₁

  letI : Algebra A₁ W' := ((algebraMap S W').comp (algebraMap A₁ S)).toAlgebra
  let f : H₁ →ₐ[A₁] W' :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp
        (e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)
      commutes' := fun c ↦ by
        change e (tBase A₁ (maximalIdeal A₁) c ⊗ₜ[A₁] (1 : S)) ⊗ₜ[S] (1 : K₁) =
          algebraMap S W' (algebraMap A₁ S c)
        rw [show tBase A₁ (maximalIdeal A₁) c = algebraMap A₁ H₁ c from rfl,
          Algebra.TensorProduct.tmul_one_eq_one_tmul, he, Algebra.TensorProduct.algebraMap_apply]
        rfl }
  let g : K₁ →ₐ[A₁] W' :=
    { toRingHom := (Algebra.TensorProduct.includeRight : K₁ →ₐ[S] W').toRingHom
      commutes' := fun c ↦ by
        change (1 : THens S I) ⊗ₜ[S] t₁ c = algebraMap S W' (algebraMap A₁ S c)
        rw [Algebra.TensorProduct.algebraMap_apply', ← ht₁]
        rfl }
  let χ : W₁ →+* W' := (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toRingHom

  letI : Algebra S W₁ :=
    ((Algebra.TensorProduct.includeRight : K₁ →ₐ[A₁] W₁).toRingHom.comp φ').toAlgebra
  let φA : S →ₐ[A₁] K₁ := { φ' with commutes' := ht₁ }
  let mW : H₁ ⊗[A₁] S →ₐ[A₁] W₁ := Algebra.TensorProduct.map (AlgHom.id A₁ H₁) φA
  have heS : ∀ a : S, e.symm (tBase S I a) = (1 : H₁) ⊗ₜ[A₁] a := fun a ↦
    (RingEquiv.symm_apply_eq e).2 (he a).symm
  let f₂ : THens S I →ₐ[S] W₁ :=
    { toRingHom := mW.toRingHom.comp e.symm.toRingHom
      commutes' := fun a ↦ by
        change mW (e.symm (tBase S I a)) = (1 : H₁) ⊗ₜ[A₁] φ' a
        rw [heS]
        rfl }
  let g₂ : K₁ →ₐ[S] W₁ :=
    { toRingHom := (Algebra.TensorProduct.includeRight : K₁ →ₐ[A₁] W₁).toRingHom
      commutes' := fun _ ↦ rfl }
  let lam : W' →+* W₁ := (Algebra.TensorProduct.lift f₂ g₂ fun _ _ ↦ Commute.all _ _).toRingHom
  have hlam : ∀ x, lam (χ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul h k =>
      have e1 : χ (h ⊗ₜ k) = (e (h ⊗ₜ[A₁] (1 : S))) ⊗ₜ[S] (1 : K₁) *
          ((1 : THens S I) ⊗ₜ[S] k) := Algebra.TensorProduct.lift_tmul _ _ _ h k
      have e2 : lam ((e (h ⊗ₜ[A₁] (1 : S))) ⊗ₜ[S] (1 : K₁)) = h ⊗ₜ[A₁] (1 : K₁) := by
        change f₂ (e (h ⊗ₜ[A₁] (1 : S))) * g₂ 1 = _
        rw [map_one, mul_one]
        change mW (e.symm (e (h ⊗ₜ[A₁] (1 : S)))) = _
        rw [RingEquiv.symm_apply_apply]
        change h ⊗ₜ[A₁] φ' 1 = _
        rw [map_one]
      have e3 : lam ((1 : THens S I) ⊗ₜ[S] k) = (1 : H₁) ⊗ₜ[A₁] k := by
        change f₂ 1 * g₂ k = _
        rw [map_one, one_mul]
        rfl
      rw [e1, map_mul, e2, e3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  letI := (tBase S (maximalIdeal S)).toAlgebra
  have hW : Subsingleton (SmallEtaleCohomology (Spec (.of W')) (const (Spec (.of W')) Λ) v) :=
    subsingleton_H_tensor_of_ringEquiv r hr Λ v hW''
  exact subsingleton_H_of_ringRetract χ lam hlam Λ v hW

end WeilConjectures.Etale
end

end
