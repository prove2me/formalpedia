-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_completedOpen_appTop
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:53:28.451423+00:00
-- url     : https://prove2.me/submissions/1eeb0c37-109b-4264-b40d-afc3df6cc9cd

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Theorems.hex_a8.hex_7c.Thm_WeilConjectures_Etale_bijective_appTop_of_isOpenImmersion
import Theorems.hex_70.hex_dc.Thm_WeilConjectures_Etale_bijective_restrict_congr
import Theorems.hex_bc.hex_db.Thm_WeilConjectures_Etale_formalPowerSeries_punctured_sections_equiv
import Theorems.hex_ed.hex_38.Thm_WeilConjectures_Etale_preimage_preimage_eq
import Theorems.hex_20.hex_e3.Thm_WeilConjectures_Etale_ringEquiv_eq_of_trunc_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_completedOpen_appTop`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Hartogs on $\hat U$: $\Gamma(\operatorname{Spec}A[[t]])\to\Gamma(\hat U)$ is bijective -/
theorem _root_.solution (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (hT : ∀ n z, Polynomial.henselianPowerQuotientEquiv A n
        (Polynomial.henselianCompletionEval A n z) =
      Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n) (PowerSeries.trunc n (eC z))) :
    Function.Bijective (completedOpen A V eC).ι.appTop := by
  obtain ⟨c, e, hc1, -, he, hrest⟩ := formalPowerSeries_punctured_sections_equiv A V hV
  have heq : e = eC := ringEquiv_eq_of_trunc_eq e eC fun n z ↦ (he n z).symm.trans (hT n z)
  subst heq
  obtain ⟨-, -, -, hres, -⟩ := hrest
  have hring : CommRingCat.ofHom (tBase A (maximalIdeal A)) ≫
      CommRingCat.ofHom (((e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
        (AdicCompletion (Polynomial.henselianVariableIdeal A)
          (Polynomial.henselianOrigin A)))).comp c.toRingHom)) =
      CommRingCat.ofHom (algebraMap A (Polynomial.henselianOrigin A)) ≫
        CommRingCat.ofHom (formalCompletionMap A e) := by
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ congrArg (formalCompletionMap A e) (hc1 a))
  have hU : (completedOpen A V e).ι.opensRange =
      Spec.map (CommRingCat.ofHom ((e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
        (AdicCompletion (Polynomial.henselianVariableIdeal A)
          (Polynomial.henselianOrigin A)))).comp c.toRingHom)) ⁻¹ᵁ
        (Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A))) ⁻¹ᵁ V) := by
    rw [Scheme.Opens.opensRange_ι]
    change Spec.map (CommRingCat.ofHom (formalCompletionMap A e)) ⁻¹ᵁ
      (Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial.henselianOrigin A))) ⁻¹ᵁ V) = _
    exact preimage_preimage_eq _ _ _ _
      (by rw [← Spec.map_comp, ← Spec.map_comp, hring]) _
  exact bijective_appTop_of_isOpenImmersion _ (bijective_restrict_congr hU hres)

end WeilConjectures.Etale
end

end
