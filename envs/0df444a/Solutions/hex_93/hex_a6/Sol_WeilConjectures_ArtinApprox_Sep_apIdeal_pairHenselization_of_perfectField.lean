-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:49:58.828884+00:00
-- url     : https://prove2.me/submissions/b19cf9eb-096c-4d66-9ec6-97fbff924c3b

import Mathlib
import Definitions.hex_20.hex_f1.Def_WeilConjectures_ArtinApprox_SepReductionHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField`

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

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox.Sep

universe u

section AllPoints

/-- Artin approximation for henselizations over a perfect field -/
theorem _root_.solution (K : Type u) [Field K] [PerfectField K]
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B] :
    APIdeal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B)))) := by
  classical
  have : Algebra.EssFiniteType K (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType K (B ⧸ maximalIdeal B))
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K
    (ResidueField B)
  have hind : AlgebraicIndependent K ((↑) : s → ResidueField B) := hs.1
  have hinj := algebraicIndependent_iff_injective_aeval.mp hind
  choose t ht using fun i : s ↦ residue_surjective (i : ResidueField B)
  let φ₀ : MvPolynomial s K →ₐ[K] B := aeval t
  have hres : ∀ p, residue B (φ₀ p) = aeval (fun i : s ↦ (i : ResidueField B)) p := by
    intro p
    have : (IsScalarTower.toAlgHom K B (ResidueField B)).comp φ₀ =
        aeval (fun i : s ↦ (i : ResidueField B)) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [φ₀, ht, ResidueField.algebraMap_eq]
    exact AlgHom.congr_fun this p
  have hunit : ∀ p : nonZeroDivisors (MvPolynomial s K), IsUnit (φ₀.toRingHom p) := by
    intro p
    rw [← residue_ne_zero_iff_isUnit]
    change residue B (φ₀ p) ≠ 0
    rw [hres]
    intro h0
    exact nonZeroDivisors.coe_ne_zero p (hinj (h0.trans (map_zero _).symm))
  let K' := FractionRing (MvPolynomial s K)
  let j : K' →+* B := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial s K)) hunit
  have hj : ∀ p, j (algebraMap (MvPolynomial s K) K' p) = φ₀ p := fun p ↦
    IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial s K)) hunit p
  letI : Algebra K' B := j.toAlgebra
  have : IsScalarTower K K' B := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K B c = j (algebraMap K K' c)
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial s K) K', hj, AlgHom.commutes]
  have : Algebra.EssFiniteType K' B := Algebra.EssFiniteType.of_comp K K' B
  have : Algebra.EssFiniteType K' (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType K' (B ⧸ maximalIdeal B))

  set E := IntermediateField.adjoin K (Set.range ((↑) : s → ResidueField B))
  let eE : K' ≃ₐ[K] E := hind.aevalEquivField
  have hcomp : algebraMap K' (ResidueField B) = E.val.toRingHom.comp eE.toAlgHom.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial s K)) ?_
    refine RingHom.ext fun p ↦ ?_
    change algebraMap K' (ResidueField B) (algebraMap _ K' p) =
      ((eE (algebraMap (MvPolynomial s K) K' p) : E) : ResidueField B)
    change residue B (j _) = _
    rw [hj, hres]
    exact (hind.aevalEquivField_algebraMap_apply_coe p).symm
  have hback : ∀ e : E, algebraMap K' (ResidueField B) (eE.symm e) = e := by
    intro e
    rw [RingHom.congr_fun hcomp (eE.symm e)]
    change ((eE (eE.symm e) : E) : ResidueField B) = e
    rw [AlgEquiv.apply_symm_apply]
  have hE : E = IntermediateField.adjoin K (s : Set (ResidueField B)) := by
    have : Set.range ((↑) : s → ResidueField B) = (s : Set (ResidueField B)) := by
      ext x
      simp
    rw [← this]
  have : Algebra.IsSeparable E (ResidueField B) := by
    rw [hE]
    exact hsep
  have hsep' : Algebra.IsSeparable K' (ResidueField B) :=
    Algebra.IsSeparable.of_equiv_equiv eE.symm.toRingEquiv (RingEquiv.refl _)
      (RingHom.ext fun e ↦ hback e)
  have hfin : Module.Finite K' (ResidueField B) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact artinApproxHyp_sep K' B hfin hsep'

end AllPoints

end WeilConjectures.ArtinApprox.Sep
end

end
