-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_split_levelZero_of_generic_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:18.062845+00:00
-- url     : https://prove2.me/submissions/47927265-6de4-4f85-ad1e-d5787e02772e

import Mathlib
import Theorems.hex_0b.hex_f3.Thm_AlgebraicGeometry_finite_etale_generic_restriction_bijective
import Theorems.hex_db.hex_6c.Thm_Polynomial_henselianPowerQuotientEquiv_mk
import Theorems.hex_36.hex_1d.Thm_WeilConjectures_Etale_isFinite_etale_restrict_of_etaleAt
import Theorems.hex_e0.hex_8b.Thm_WeilConjectures_Etale_originalLevel_zero_integral_normal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_split_levelZero_of_generic_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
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

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open scoped TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem isFinite_splitProjection (P : Scheme.{0}) (d : ℕ) : IsFinite (splitProjection P d) := by
  change IsFinite (Sigma.desc (fun _ : Fin d => 𝟙 P))
  induction d with
  | zero =>
    have hInitial : IsInitial (∐ fun _ : Fin 0 => P) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => i.elim0)
        (fun _ _ => Sigma.hom_ext _ _ fun i => i.elim0)
    have hEmpty := isInitial_iff_isEmpty.mp ⟨hInitial⟩
    infer_instance
  | succ d ih =>
    let t := extendCofanIsColimit (fun _ : Fin (d + 1) => P)
      (colimit.isColimit (Discrete.functor fun _ : Fin d => P))
      (coprodIsCoprod P (∐ fun _ : Fin d => P))
    let e : (∐ fun _ : Fin (d + 1) => P) ≅ P ⨿ (∐ fun _ : Fin d => P) :=
      (colimit.isColimit _).coconePointUniqueUpToIso t
    have hfac : Sigma.desc (fun _ : Fin (d + 1) => 𝟙 P) =
        e.hom ≫ coprod.desc (𝟙 P) (Sigma.desc fun _ : Fin d => 𝟙 P) := by
      refine Sigma.hom_ext _ _ fun i => ?_
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [Sigma.ι_desc, ← Category.assoc]
        erw [colimit.comp_coconePointUniqueUpToIso_hom]
        simp [extendCofan]
        erw [coprod.inl_desc]
      · rw [Sigma.ι_desc, ← Category.assoc]
        erw [colimit.comp_coconePointUniqueUpToIso_hom]
        simp [extendCofan]
        exact (Sigma.ι_desc (fun _ : Fin d => 𝟙 P) k).symm.trans
          ((congrArg (fun x => Sigma.ι (fun _ : Fin d => P) k ≫ x)
            (coprod.inr_desc (𝟙 P) (Sigma.desc fun _ : Fin d => 𝟙 P)).symm).trans
              (Category.assoc _ _ _).symm)
    rw [hfac]
    infer_instance

private theorem nonempty_iso_of_generic_iso (X : Scheme.{0}) [IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (W T : Over X) [IsFinite W.hom] [Etale W.hom] [IsFinite T.hom] [Etale T.hom]
    (eg : (Over.pullback (X.fromSpecStalk (genericPoint X))).obj W ≅
      (Over.pullback (X.fromSpecStalk (genericPoint X))).obj T) :
    Nonempty (W ≅ T) := by
  obtain ⟨φ, hφ⟩ := (finite_etale_generic_restriction_bijective X hnormal W T).2 eg.hom
  obtain ⟨ψ, hψ⟩ := (finite_etale_generic_restriction_bijective X hnormal T W).2 eg.inv
  have hφ' : (Over.pullback (X.fromSpecStalk (genericPoint X))).map φ = eg.hom := hφ
  have hψ' : (Over.pullback (X.fromSpecStalk (genericPoint X))).map ψ = eg.inv := hψ
  have h1 : φ ≫ ψ = 𝟙 W := (finite_etale_generic_restriction_bijective X hnormal W W).1 (by
    change (Over.pullback _).map (φ ≫ ψ) = (Over.pullback _).map (𝟙 W)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hφ', hψ', Iso.hom_inv_id])
  have h2 : ψ ≫ φ = 𝟙 T := (finite_etale_generic_restriction_bijective X hnormal T T).1 (by
    change (Over.pullback _).map (ψ ≫ φ) = (Over.pullback _).map (𝟙 T)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hψ', hφ', Iso.inv_hom_id])
  exact ⟨⟨φ, ψ, h1, h2⟩⟩

private def productSpectrumSplit {L D : Type} [Field L] [CommRing D] [Algebra L D] (d : ℕ)
    (e : D ≃ₐ[L] (Fin d → L)) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L D))) ≅
      Over.mk (splitProjection (Spec (CommRingCat.of L)) d) := by
  let ε : Fin d ≃ ULift.{0} (Fin d) := Equiv.ulift.symm
  let R : ULift.{0} (Fin d) → CommRingCat.{0} := fun _ => CommRingCat.of L
  let f : ULift.{0} (Fin d) → Scheme.{0} := fun i => Spec (R i)
  let eA : D ≃ₐ[L] ((i : ULift.{0} (Fin d)) → L) :=
    e.trans (AlgEquiv.piCongrLeft L (fun _ : ULift.{0} (Fin d) => L) ε)
  let ψ : Spec (CommRingCat.of D) ≅ Spec (CommRingCat.of ((i : ULift.{0} (Fin d)) → R i)) :=
    { hom := Spec.map (CommRingCat.ofHom (eA.symm : ((i : ULift.{0} (Fin d)) → L) →+* D))
      inv := Spec.map (CommRingCat.ofHom (eA : D →+* ((i : ULift.{0} (Fin d)) → L)))
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext x
        simp
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext x
        simp }
  let φ : Spec (CommRingCat.of D) ≅ ∐ (f ∘ ε) :=
    ψ ≪≫ (asIso (sigmaSpec R)).symm ≪≫ (Sigma.reindex ε f).symm
  refine Over.isoMk φ ?_
  change φ.hom ≫ Sigma.desc (fun _ : Fin d => 𝟙 (Spec (CommRingCat.of L))) =
    Spec.map (CommRingCat.ofHom (algebraMap L D))
  rw [← Iso.eq_inv_comp]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc]
  simp only [φ, ψ, Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  erw [Sigma.ι_reindex_hom_assoc, ι_sigmaSpec_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  simp [eA, ε]

private theorem henselianOrigin_mod_t_surj (R : Type) [CommRing R] [HenselianLocalRing R]
    (z : henselianOrigin R) : ∃ a : R,
      Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1)) (algebraMap R (henselianOrigin R) a) =
        Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1)) z := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (henselianPowerQuotientEquiv R (0 + 1) (Ideal.Quotient.mk _ z))
  refine ⟨p.coeff 0, (henselianPowerQuotientEquiv R (0 + 1)).injective ?_⟩
  change henselianPowerQuotientEquiv R (0 + 1) (Ideal.Quotient.mk _
    (algebraMap R[X] (henselianOrigin R) (C (p.coeff 0)))) = _
  rw [henselianPowerQuotientEquiv_mk, ← hp, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    zero_add, pow_one, X_dvd_iff]
  simp

private theorem henselianOrigin_mod_t_inj (R : Type) [CommRing R] [HenselianLocalRing R] :
    Function.Injective fun a : R =>
      Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1)) (algebraMap R (henselianOrigin R) a) := by
  intro a b hab
  have h := congrArg (henselianPowerQuotientEquiv R (0 + 1)) hab
  change henselianPowerQuotientEquiv R (0 + 1) (Ideal.Quotient.mk _
    (algebraMap R[X] (henselianOrigin R) (C a))) = henselianPowerQuotientEquiv R (0 + 1)
      (Ideal.Quotient.mk _ (algebraMap R[X] (henselianOrigin R) (C b))) at h
  rw [henselianPowerQuotientEquiv_mk, henselianPowerQuotientEquiv_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton, zero_add, pow_one, X_dvd_iff] at h
  simpa [sub_eq_zero] using h

/-- A finite étale cover split at the generic point is split at level zero -/
theorem _root_.solution
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsDomain R] [IsIntegrallyClosed R]
    (V : TopologicalSpace.Opens (PrimeSpectrum R))
    (hV : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ V)
    (C : Type) [CommRing C] [Algebra (henselianOrigin R) C] [Module.Finite (henselianOrigin R) C]
    [Algebra.FinitePresentation (henselianOrigin R) C]
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C))) ⟨Q, hQ⟩ ∈
        originalOpen R V → Algebra.IsEtaleAt (henselianOrigin R) Q)
    (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra (henselianOrigin R) F]
    [IsScalarTower R (henselianOrigin R) F]
    (hker : henselianPowerIdeal R (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin R) F))
    (r : ℕ) (hsplit : Nonempty ((F ⊗[henselianOrigin R] C) ≃ₐ[F] (Fin r → F))) :
    ∃ (_ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C)) ∣_
        originalOpen R V))
      (hE : Etale (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C)) ∣_
        originalOpen R V)),
      Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen R V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom
          (algebraMap (henselianOrigin R) C)) ∣_ originalOpen R V) hE) ≅
        splitObject (originalLevel R V 0) r) := by
  classical
  obtain ⟨hfin, hE⟩ := isFinite_etale_restrict_of_etaleAt (henselianOrigin R) C
    (originalOpen R V) het
  obtain ⟨hint, hnormal, hinj⟩ := originalLevel_zero_integral_normal R V hV
  refine ⟨hfin, hE, ?_⟩
  set hO := henselianOrigin R
  set I := henselianPowerIdeal R (0 + 1)
  set O := originalOpen R V
  set f := Spec.map (CommRingCat.ofHom (algebraMap hO C))
  set mkS := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  set X := originalLevel R V 0
  set π := f ∣_ O
  let p₁ : X ⟶ O := pullback.fst O.ι mkS
  let p₂ : X ⟶ Spec (CommRingCat.of (hO ⧸ I)) := pullback.snd O.ι mkS
  let j := X.fromSpecStalk (genericPoint X)
  let K := X.functionField
  let W : Over X := Over.mk (pullback.snd π p₁)
  let T : Over X := Over.mk (splitProjection X r)
  haveI : IsFinite W.hom := by dsimp [W]; infer_instance
  haveI : Etale W.hom := by dsimp [W]; infer_instance
  haveI : IsFinite T.hom := isFinite_splitProjection X r
  haveI : Etale T.hom := splitProjectionEtale X r

  let ψ : CommRingCat.of hO ⟶ K := Spec.preimage (j ≫ p₁ ≫ O.ι)
  have hψ : Spec.map ψ = j ≫ p₁ ≫ O.ι := Spec.map_preimage _
  let φ₀ : CommRingCat.of (hO ⧸ I) ⟶ K := Spec.preimage (j ≫ p₂)
  have hψφ : ψ = CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ φ₀ := by
    apply Spec.map_injective
    rw [hψ, Spec.map_comp, Spec.map_preimage, Category.assoc]
    congr 1
    exact pullback.condition
  have hψz : ∀ z : hO, ψ.hom z = φ₀.hom (Ideal.Quotient.mk I z) := fun z => by
    rw [hψφ]; rfl
  let ρ : R →+* K := φ₀.hom.comp ((Ideal.Quotient.mk I).comp (algebraMap R hO))
  have hρ : Function.Injective ρ := hinj.comp (henselianOrigin_mod_t_inj R)
  let σ : F →+* K := IsFractionRing.lift hρ
  have hσ : σ.comp (algebraMap hO F) = ψ.hom := by
    ext z
    obtain ⟨a, ha⟩ := henselianOrigin_mod_t_surj R z
    have hz : algebraMap hO F z = algebraMap hO F (algebraMap R hO a) := by
      have h1 : algebraMap R hO a - z ∈ I := Ideal.Quotient.eq.mp ha
      have h2 := hker h1
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
      exact h2.symm
    rw [RingHom.comp_apply, hz, ← IsScalarTower.algebraMap_apply, hψz, ← ha]
    exact IsFractionRing.lift_algebraMap hρ a
  letI : Algebra hO K := ψ.hom.toAlgebra
  letI : Algebra F K := σ.toAlgebra
  haveI : IsScalarTower hO F K := IsScalarTower.of_algebraMap_eq fun z => by
    change ψ.hom z = σ (algebraMap hO F z)
    rw [← hσ]; rfl
  obtain ⟨eF⟩ := hsplit
  let eK : (K ⊗[hO] C) ≃ₐ[K] (Fin r → K) :=
    (Algebra.TensorProduct.cancelBaseChange hO F K K C).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl eF).trans
        (Algebra.TensorProduct.piScalarRight F K K (Fin r)))

  let k := Spec.map (CommRingCat.ofHom (algebraMap hO K))
  have h4 : (j ≫ p₁) ≫ O.ι = k := by rw [Category.assoc, ← hψ]; rfl
  let sqO := (isPullback_morphismRestrict f O).flip
  let e2 : Over.mk π ≅ (Over.pullback O.ι).obj (Over.mk f) :=
    Over.isoMk sqO.isoPullback (by
      change sqO.isoPullback.hom ≫ pullback.snd f O.ι = π
      exact sqO.isoPullback_hom_snd)
  let e1 : (Over.pullback j).obj W ≅ (Over.pullback (j ≫ p₁)).obj (Over.mk π) :=
    ((Over.pullbackComp j p₁).app (Over.mk π)).symm
  let e3 : (Over.pullback (j ≫ p₁)).obj (Over.mk π) ≅
      (Over.pullback ((j ≫ p₁) ≫ O.ι)).obj (Over.mk f) :=
    (Over.pullback (j ≫ p₁)).mapIso e2 ≪≫ ((Over.pullbackComp (j ≫ p₁) O.ι).app (Over.mk f)).symm
  let e4 : (Over.pullback ((j ≫ p₁) ≫ O.ι)).obj (Over.mk f) ≅ (Over.pullback k).obj (Over.mk f) :=
    eqToIso (congrArg (fun z => (Over.pullback z).obj (Over.mk f)) h4)
  let e5 : (Over.pullback k).obj (Over.mk f) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[hO] C)))) :=
    Over.isoMk (pullbackSymmetry f k ≪≫ pullbackSpecIso hO K C) (by
      simp only [Iso.trans_hom, Category.assoc, Over.mk_hom, Over.pullback_obj_hom]
      erw [pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst])
  let eT : (Over.pullback j).obj T ≅ Over.mk (splitProjection (Spec K) r) :=
    Over.isoMk (splitSquare j r).isoPullback.symm (by
      change (splitSquare j r).isoPullback.inv ≫ splitProjection (Spec K) r =
        pullback.snd (splitProjection X r) j
      exact (splitSquare j r).isoPullback_inv_snd)
  let eg : (Over.pullback j).obj W ≅ (Over.pullback j).obj T :=
    e1 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ productSpectrumSplit r eK ≪≫ eT.symm
  obtain ⟨φ⟩ := nonempty_iso_of_generic_iso X hnormal W T eg
  exact ⟨MorphismProperty.Over.isoMk ((Over.forget X).mapIso φ) (Over.w φ.hom)⟩

end WeilConjectures.Etale
end

end
