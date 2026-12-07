-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.hasESurj_Ysh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:33.478162+00:00
-- url     : https://prove2.me/submissions/359eba29-bd94-43b5-8214-51e7bfd4b2af

import Mathlib
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.hasESurj_Ysh`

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

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

include K in

/-- Surjectivity on the strict henselization of a base change -/
theorem _root_.solution : HasESurj (pullback g (tc t)) := by
  refine HasESurj.of_cover fun w ↦ ?_
  obtain ⟨_, ⟨Ua, hUa, rfl⟩, hxU, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pullback.fst g (tc t) w))
      isOpen_univ
  have : IsAffine Ua := hUa
  obtain ⟨u, hu⟩ : pullback.fst g (tc t) w ∈ Set.range (Scheme.Opens.ι Ua) := by rwa [Scheme.Opens.range_ι]
  obtain ⟨v, -, hv⟩ := Scheme.Pullback.exists_preimage_pullback u w hu

  have hU : HasESurj Ua := by
    have := lft_toK K g
    exact hasESurj_of_lft K ((Scheme.Opens.ι Ua) ≫ g ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
  have hlim : HasESurj (pullback (Scheme.Opens.ι Ua ≫ g) (tc t)) := hasESurj_bc _ t hU
  exact ⟨pullback (Scheme.Opens.ι Ua) (pullback.fst g (tc t)), pullback.snd _ _, inferInstance, ⟨v, hv⟩,
    HasESurj.of_etale (pullbackRightPullbackFstIso g (tc t) (Scheme.Opens.ι Ua)).hom hlim⟩

end WeilConjectures.TraceFormula.Proj
end

end
