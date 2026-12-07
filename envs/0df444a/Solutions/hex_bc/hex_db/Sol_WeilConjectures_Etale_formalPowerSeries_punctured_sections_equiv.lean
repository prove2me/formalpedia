-- Prove2me | solution 1 for WeilConjectures.Etale.formalPowerSeries_punctured_sections_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:18.778508+00:00
-- url     : https://prove2.me/submissions/ab599d4d-0b81-430d-915d-deb4d7a952db

import Mathlib
import Theorems.hex_3f.hex_92.Thm_WeilConjectures_Etale_formalPowerSeries_sections_restrict_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formalPowerSeries_punctured_sections_equiv`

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
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

universe u

/-- $H^0(\hat U,\mathcal O)=A[[t]]$ -/
theorem _root_.solution
    (A : Type) [ringA : CommRing A] [henselianA : HenselianLocalRing A]
    [noetherianA : IsNoetherianRing A] [domainA : IsDomain A]
    [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (codimensionV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ (c : THens A (maximalIdeal A) ≃+* Polynomial.henselianOrigin A)
      (e : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A),
      (∀ a : A, c (tBase A (maximalIdeal A) a) =
        algebraMap A (Polynomial.henselianOrigin A) a) ∧
      (∀ r : (Polynomial A), c (algebraMap (Polynomial A) (THens A (maximalIdeal A)) r) =
        algebraMap (Polynomial A) (Polynomial.henselianOrigin A) r) ∧
      (∀ (n : ℕ) (z : AdicCompletion (Polynomial.henselianVariableIdeal A)
          (Polynomial.henselianOrigin A)),
        Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (e z))) ∧
      let f : THens A (maximalIdeal A) →+* PowerSeries A :=
        (e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
          (AdicCompletion (Polynomial.henselianVariableIdeal A)
            (Polynomial.henselianOrigin A)))).comp c.toRingHom
      let q : Spec (.of (THens A (maximalIdeal A))) ⟶ Spec (.of A) :=
        Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
      let p : Spec (.of (PowerSeries A)) ⟶ Spec (.of (THens A (maximalIdeal A))) :=
        Spec.map (CommRingCat.ofHom f)
      let Uhat := p ⁻¹ᵁ (q ⁻¹ᵁ V)
      let res := (Spec (.of (PowerSeries A))).presheaf.map
        (homOfLE (show Uhat ≤ ⊤ from le_top)).op
      f.Flat ∧ PrimeSpectrum.ComplementCodimAtLeastTwo Uhat ∧
      (∀ x : Spec (.of (PowerSeries A)),
        ringKrullDim ((Spec (.of (PowerSeries A))).presheaf.stalk x) ≤ 1 → x ∈ Uhat) ∧
      Function.Bijective res ∧
      ∃ E : Γ(Uhat.toScheme, ⊤) ≃+* PowerSeries A,
        (∀ s : Γ(Spec (.of (PowerSeries A)), ⊤),
          E (Uhat.topIso.inv (res s)) = (Scheme.ΓSpecIso (.of (PowerSeries A))).hom s) ∧
        (∀ a : PowerSeries A,
          E.symm a = Uhat.topIso.inv (res ((Scheme.ΓSpecIso (.of (PowerSeries A))).inv a))) ∧
        (∀ s : Γ(Spec (.of (THens A (maximalIdeal A))), ⊤),
          E (Uhat.topIso.inv (res (p.appTop s))) =
            f ((Scheme.ΓSpecIso (.of (THens A (maximalIdeal A)))).hom s)) ∧
        (∀ (n : ℕ) (z : AdicCompletion (Polynomial.henselianVariableIdeal A)
            (Polynomial.henselianOrigin A)),
          Polynomial.henselianPowerQuotientEquiv A n
            (Polynomial.henselianCompletionEval A n z) =
          Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
            (PowerSeries.trunc n (E (Uhat.topIso.inv
              (res ((Scheme.ΓSpecIso (.of (PowerSeries A))).inv (e z))))))) := by
  obtain ⟨c, e, coefficients, polynomials, truncations,
      flatMap, codimension, lowDimension, restrictionBijective⟩ :=
    formalPowerSeries_sections_restrict_bijective A V codimensionV
  refine ⟨c, e, coefficients, polynomials, truncations,
    flatMap, codimension, lowDimension, restrictionBijective, ?_⟩
  let f : THens A (maximalIdeal A) →+* PowerSeries A :=
    (e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
      (AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A)))).comp c.toRingHom
  let q : Spec (.of (THens A (maximalIdeal A))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
  let p : Spec (.of (PowerSeries A)) ⟶ Spec (.of (THens A (maximalIdeal A))) :=
    Spec.map (CommRingCat.ofHom f)
  let Uhat := p ⁻¹ᵁ (q ⁻¹ᵁ V)
  let res : Γ(Spec (.of (PowerSeries A)), ⊤) →+*
      Γ(Spec (.of (PowerSeries A)), Uhat) :=
    ((Spec (.of (PowerSeries A))).presheaf.map
      (homOfLE (show Uhat ≤ ⊤ from le_top)).op).hom
  let openIso : Γ(Uhat.toScheme, ⊤) ≃+* Γ(Spec (.of (PowerSeries A)), Uhat) :=
    Uhat.topIso.commRingCatIsoToRingEquiv
  let globalIso : Γ(Spec (.of (PowerSeries A)), ⊤) ≃+* PowerSeries A :=
    (Scheme.ΓSpecIso (.of (PowerSeries A))).commRingCatIsoToRingEquiv
  have hres : Function.Bijective res := restrictionBijective

  let E : Γ(Uhat.toScheme, ⊤) ≃+* PowerSeries A :=
    openIso.trans ((RingEquiv.ofBijective res hres).symm.trans globalIso)
  have mapRestriction : ∀ s, E (openIso.symm (res s)) = globalIso s := by
    intro s
    change globalIso ((RingEquiv.ofBijective res hres).symm (openIso (openIso.symm (res s)))) =
      globalIso s
    rw [RingEquiv.apply_symm_apply]
    exact congrArg globalIso ((RingEquiv.ofBijective res hres).symm_apply_apply s)
  have inverseRestriction : ∀ a, E.symm a = openIso.symm (res (globalIso.symm a)) := fun _ ↦ rfl
  refine ⟨E, mapRestriction, inverseRestriction, ?_, ?_⟩
  · intro s
    calc
      E (Uhat.topIso.inv (res (p.appTop s))) =
          (Scheme.ΓSpecIso (.of (PowerSeries A))).hom (p.appTop s) := mapRestriction _
      _ = f ((Scheme.ΓSpecIso (.of (THens A (maximalIdeal A)))).hom s) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) s
  · have mapSeries (a : PowerSeries A) :
        E (Uhat.topIso.inv (res ((Scheme.ΓSpecIso (.of (PowerSeries A))).inv a))) = a := by
      change E (openIso.symm (res (globalIso.symm a))) = a
      rw [mapRestriction, RingEquiv.apply_symm_apply]
    intro n z
    rw [mapSeries]
    exact truncations n z

end WeilConjectures.Etale
end

end
