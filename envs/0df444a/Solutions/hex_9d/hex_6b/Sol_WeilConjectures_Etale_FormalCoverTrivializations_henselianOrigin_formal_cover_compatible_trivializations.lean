-- Prove2me | solution 1 for WeilConjectures.Etale.FormalCoverTrivializations.henselianOrigin_formal_cover_compatible_trivializations
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:02:14.317491+00:00
-- url     : https://prove2.me/submissions/cfea9181-4657-4a23-851b-333f5eea8449

import Mathlib
import Theorems.hex_58.hex_49.Thm_WeilConjectures_Etale_FormalCoverTrivializations_formal_power_trivialization_unique_lifts
import Theorems.hex_d0.hex_60.Thm_WeilConjectures_Etale_henselianOrigin_sections_formal_completion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.FormalCoverTrivializations.henselianOrigin_formal_cover_compatible_trivializations`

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

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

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

variable {A C : Type u} [CommRing A] [CommRing C]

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
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped Polynomial
namespace WeilConjectures.Etale.FormalCoverTrivializations

private theorem formal_trunc_class
    (A : Type u) [hA : CommRing A] (m : ℕ) (s : PowerSeries A) :
    Ideal.Quotient.mk (powerIdeal A m) ((PowerSeries.trunc (m + 1) s : A[X]) :
      PowerSeries A) = Ideal.Quotient.mk (powerIdeal A m) s := by
  have hX : Ideal.Quotient.mk (powerIdeal A m)
      ((PowerSeries.X : PowerSeries A) ^ (m + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hs := congrArg (Ideal.Quotient.mk (powerIdeal A m))
    (PowerSeries.eq_shift_mul_X_pow_add_trunc (m + 1) s)
  simpa only [map_add, map_mul, hX, mul_zero, zero_add] using hs.symm

private theorem polynomial_to_formal_bijective
    (A : Type u) [hA : CommRing A] (m : ℕ) :
    Function.Bijective (polynomialToFormal A m) := by
  constructor
  · apply (injective_iff_map_eq_zero (polynomialToFormal A m)).mpr
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (powerIdeal A m) (p : PowerSeries A) = 0 at hz
    have hp : (PowerSeries.X : PowerSeries A) ^ (m + 1) ∣ (p : PowerSeries A) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hc := PowerSeries.X_pow_dvd_iff.mp hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    simpa only [Polynomial.coeff_coe] using hc d hd
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A (m + 1))
      (PowerSeries.trunc (m + 1) s), ?_⟩
    exact formal_trunc_class A m s

private def polynomial_formal_equiv
    (A : Type u) [hA : CommRing A] (m : ℕ) :
    Polynomial.polynomialPowerQuotient A (m + 1) ≃+* powerQuotient A m :=
  RingEquiv.ofBijective (polynomialToFormal A m) (polynomial_to_formal_bijective A m)

private def henselian_formal_equiv
    (A : Type u) [hA : CommRing A] [hHensel : HenselianLocalRing A] (m : ℕ) :
    Polynomial.henselianPowerQuotient A (m + 1) ≃+* powerQuotient A m :=
  (Polynomial.henselianPowerQuotientEquiv A (m + 1)).toRingEquiv.trans
    (polynomial_formal_equiv A m)

private theorem completion_eval_class
    (A : Type u) [hA : CommRing A] [hLocal : IsLocalRing A]
    (m : ℕ) (z : Polynomial.henselianOrigin A) :
    Polynomial.henselianCompletionEval A m
        (algebraMap (Polynomial.henselianOrigin A)
          (AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)) z) =
      Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A m) z := by
  rw [AdicCompletion.algebraMap_apply]
  change Ideal.quotEquivOfEq (Polynomial.henselianVariableIdeal_pow A m)
    (AdicCompletion.evalₐ (Polynomial.henselianVariableIdeal A) m
      (AdicCompletion.of (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
        (algebraMap (Polynomial.henselianOrigin A) (Polynomial.henselianOrigin A) z))) = _
  rw [AdicCompletion.evalₐ_of, Ideal.quotEquivOfEq_mk]
  rfl

private theorem henselian_formal_class
    (A : Type u) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    (e : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (hTrunc : ∀ n z, Polynomial.henselianPowerQuotientEquiv A n
        (Polynomial.henselianCompletionEval A n z) =
      Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n) (PowerSeries.trunc n (e z)))
    (m : ℕ) (z : Polynomial.henselianOrigin A) :
    henselian_formal_equiv A m (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1)) z) =
      Ideal.Quotient.mk (powerIdeal A m) (formalCompletionMap A e z) := by
  have hz := hTrunc (m + 1)
    (algebraMap (Polynomial.henselianOrigin A)
      (AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)) z)
  rw [completion_eval_class] at hz
  change polynomial_formal_equiv A m
    (Polynomial.henselianPowerQuotientEquiv A (m + 1)
      (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1)) z)) = _
  rw [hz]
  exact formal_trunc_class A m (formalCompletionMap A e z)

private theorem henselian_formal_projection
    (A : Type u) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    (e : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (hClass : ∀ m z, henselian_formal_equiv A m
      (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1)) z) =
        Ideal.Quotient.mk (powerIdeal A m) (formalCompletionMap A e z))
    {m n : ℕ} (h : m ≤ n) (z : Polynomial.henselianPowerQuotient A (n + 1)) :
    powerProjection A h (henselian_formal_equiv A n z) =
      henselian_formal_equiv A m
        (Polynomial.henselianPowerProjection A (Nat.add_le_add_right h 1) z) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [hClass]
  change Ideal.Quotient.mk (powerIdeal A m) (formalCompletionMap A e z) =
    henselian_formal_equiv A m (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1)) z)
  exact (hClass m z).symm

private theorem actual_level_comparison
    (A : Type u) [hA : CommRing A] [hLocal : IsLocalRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (eCompletion : AdicCompletion (Polynomial.henselianVariableIdeal A)
      (Polynomial.henselianOrigin A) ≃+* PowerSeries A)
    (m : ℕ)
    (e : Polynomial.henselianPowerQuotient A (m + 1) ≃+* powerQuotient A m)
    (hClass : ∀ z, e (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1)) z) =
      Ideal.Quotient.mk (powerIdeal A m) (formalCompletionMap A eCompletion z)) :
    letI completionAlgebra : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
      (formalCompletionMap A eCompletion).toAlgebra
    ∃ eBase : level (completedOpen A V eCompletion) m ≅ originalLevel A V m,
      eBase.hom ≫ pullback.fst (originalOpen A V).ι
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Polynomial.henselianPowerIdeal A (m + 1))))) =
        levelInclusion (completedOpen A V eCompletion) m ≫
          (formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A) ∣_
            originalOpen A V) ∧
      eBase.hom ≫ pullback.snd (originalOpen A V).ι
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Polynomial.henselianPowerIdeal A (m + 1))))) =
        levelQuotientProjection (completedOpen A V eCompletion) m ≫
          Spec.map (CommRingCat.ofHom e.toRingHom) := by
  letI completionAlgebra : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
    (formalCompletionMap A eCompletion).toAlgebra
  let U := originalOpen A V
  let g := formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A)
  let qR := Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1))))
  let qS := quotientInclusion (A := A) m
  let eSpec := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have heSpec : eSpec.hom ≫ qR = qS ≫ g := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ qR = qS ≫ g
    dsimp only [qR, qS, g, quotientInclusion, formalBaseMorphism]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z
    exact hClass z
  have outer : IsPullback
      (levelInclusion (completedOpen A V eCompletion) m ≫ (g ∣_ U))
      (levelQuotientProjection (completedOpen A V eCompletion) m) U.ι (qS ≫ g) :=
    (IsPullback.of_hasPullback (g ⁻¹ᵁ U).ι qS).paste_horiz
      (isPullback_morphismRestrict g U)
  rw [← heSpec] at outer
  have bottom : IsPullback (eSpec.hom ≫ qR) eSpec.hom (𝟙 _) qR :=
    IsPullback.of_vert_isIso ⟨by simp only [CategoryTheory.Category.comp_id]⟩
  have hBase : IsPullback
      (levelInclusion (completedOpen A V eCompletion) m ≫ (g ∣_ U))
      (levelQuotientProjection (completedOpen A V eCompletion) m ≫ eSpec.hom)
      U.ι qR := by
    simpa only [CategoryTheory.Category.comp_id] using outer.paste_vert bottom
  exact ⟨hBase.isoPullback, hBase.isoPullback_hom_fst, hBase.isoPullback_hom_snd⟩

private theorem truncation_comparison_nonempty
    (A : Type u) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (eCompletion : AdicCompletion (Polynomial.henselianVariableIdeal A)
      (Polynomial.henselianOrigin A) ≃+* PowerSeries A)
    (hTrunc : ∀ n z, Polynomial.henselianPowerQuotientEquiv A n
        (Polynomial.henselianCompletionEval A n z) =
      Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
        (PowerSeries.trunc n (eCompletion z))) :
    Nonempty (TruncationComparison A V eCompletion) := by
  classical
  let hClass := henselian_formal_class A eCompletion hTrunc
  let hBase := fun m => actual_level_comparison A V eCompletion m
    (henselian_formal_equiv A m) (hClass m)
  refine ⟨{ ring := henselian_formal_equiv A
            ring_class := hClass
            ring_projection := fun h z => henselian_formal_projection A eCompletion hClass h z
            base := fun m => Classical.choose (hBase m)
            base_original := fun m => (Classical.choose_spec (hBase m)).1
            base_quotient := fun m => (Classical.choose_spec (hBase m)).2 }⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- Completion of $A\langle t\rangle$ and lifting of trivializations of finite étale covers of $V'$ -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    [hClosed : IsSepClosed (IsLocalRing.ResidueField A)]
    [hNoeth : IsNoetherianRing A] [hDomain : IsDomain A] [hNormal : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ eCompletion : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A,
      (∀ n z, Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (eCompletion z))) ∧
      Function.Injective (formalCompletionMap A eCompletion) ∧
      (formalCompletionMap A eCompletion).Flat ∧
      Nonempty (TruncationComparison A V eCompletion) ∧
      (letI completionAlgebra : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
        (formalCompletionMap A eCompletion).toAlgebra
       ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme)
         [hFinite : IsFinite π] [hEtale : Etale π],
         let Uhat := completedOpen A V eCompletion
         let E := completedObject (S := PowerSeries A) π
         (∀ m, IsFinite (levelObject Uhat E m).hom) ∧
         ∀ (r : ℕ) (e0 : Trivialization Uhat E r 0),
           (∀ m, ∃! e : Trivialization Uhat E r m,
             restrictTrivialization Uhat E r (Nat.zero_le m) e = e0) ∧
           ∃! e : (∀ m, Trivialization Uhat E r m),
             IsLiftFamily Uhat E r e0 e) := by
  obtain ⟨eCompletion, hTrunc, hInjective, hFlat, hSections⟩ :=
    WeilConjectures.Etale.henselianOrigin_sections_formal_completion A V hV
  refine ⟨eCompletion, hTrunc, hInjective, hFlat,
    truncation_comparison_nonempty A V eCompletion hTrunc, ?_⟩
  letI completionAlgebra : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
    (formalCompletionMap A eCompletion).toAlgebra
  intro Vprime π hFinite hEtale
  haveI hCompleted : IsFinite (completedObject (S := PowerSeries A) π).hom := by
    change IsFinite (completedCoverToOpen (S := PowerSeries A) π)
    infer_instance
  refine ⟨?_, ?_⟩
  · intro m
    change IsFinite (pullback.snd (completedObject (S := PowerSeries A) π).hom
      (levelInclusion (completedOpen A V eCompletion) m))
    exact MorphismProperty.pullback_snd (P := @IsFinite) _ _ hCompleted
  · intro r e0
    exact formal_power_trivialization_unique_lifts A
      (completedOpen A V eCompletion) (completedObject (S := PowerSeries A) π) r e0

end WeilConjectures.Etale.FormalCoverTrivializations
end

end
