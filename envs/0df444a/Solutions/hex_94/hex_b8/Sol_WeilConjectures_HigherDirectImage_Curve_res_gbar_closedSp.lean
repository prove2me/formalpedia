-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.res_gbar_closedSp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:59:15.857347+00:00
-- url     : https://prove2.me/submissions/91d174a4-a907-48c0-8dc6-c53939a5a5d4

import Mathlib
import Definitions.hex_e4.hex_3e.Def_WeilConjectures_HigherDirectImage_CurveSpSquare
import Definitions.hex_29.hex_25.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy2
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.res_gbar_closedSp`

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

open private FiniteFields.Etale.middleLiftCover FiniteFields.Etale.relationCover FiniteFields.Etale.relationPointCover FiniteFields.Etale.relationPointIndex FiniteFields.Etale.relationPointMiddleCoefficient FiniteFields.Etale.relationPointMiddleSubgroup FiniteFields.Etale.relationPointParameter FiniteFields.Etale.relationPointScheme FiniteFields.Etale.relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private middleLiftCover relationCover relationPointCover relationPointIndex relationPointMiddleCoefficient relationPointMiddleSubgroup relationPointParameter relationPointScheme relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

section LocalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact) (A C : Ab.{u + 1})
  (eA : S.X₁ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A)
  (eC : S.X₃ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
  [Finite (ToType A)] [Finite (ToType C)]

include hS

include A eA

private instance relationPointMiddleCoefficient_finite
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Finite (ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) := by
  let f : ToType A × ToType C →
      ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    fun ac => ⟨relationPointParameter S hS A C eA eC j y ac, ⟨ac, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z, ⟨ac, rfl⟩⟩
  exact ⟨ac, rfl⟩

end LocalConstantExtension

section GlobalConstantExtension

variable {X : Scheme.{u}}
  (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact)

include hS

end GlobalConstantExtension

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.smallEtaleMap FiniteFields.Etale.smallEtaleMap_compatiblePreserving FiniteFields.Etale.smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private smallEtaleMap smallEtaleMap_compatiblePreserving smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

private instance smallEtaleMap_isContinuous {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).IsContinuous
      (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleMap_compatiblePreserving U) (smallEtaleMap_coverPreserving U)

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.finiteLocallyConstantMorphismCoefficient FiniteFields.Etale.finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace FiniteFields.Etale
open private finiteLocallyConstantMorphismCoefficient finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private instance finiteLocallyConstantCokernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := Q.coefficient_finite j.1.2
  apply Finite.of_surjective
    (cokernel.π (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.epi_iff_surjective]
  infer_instance

end FiniteFields.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

/-- `closedSp` read on the geometric fibre -/
theorem _root_.solution (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hF : HenselPair.IsTorsionSheaf F)
    (x : Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
      ((smallEtalePullback (pO D s)).obj F) q) :
    ∃ θ : (smallEtalePullback (gT D α)).obj ((smallEtalePullback (pO D s)).obj F) ⟶
        (smallEtalePullback (gbar D t)).obj ((smallEtalePullback (i0 D t)).obj
          ((smallEtalePullback (pO D t)).obj F)), IsIso θ ∧
      res (gbar D t) _ q (closedSp D α K q F hF (res (i0 D s) _ q x)) =
        (res (gT D α) _ q x).comp (Ext.mk₀ θ) (add_zero q) := by
  have hx : (resI0Equiv D s K q F hF).symm (res (i0 D s) _ q x) = x :=
    (resI0Equiv D s K q F hF).symm_apply_apply x
  have e : closedSp D α K q F hF (res (i0 D s) _ q x) =
      res (i0 D t) _ q ((res (phiXO D α) _ q x).comp (Ext.mk₀ (kappa D α F).hom) (add_zero q)) := by
    change res (i0 D t) _ q (CohColim.push (kappa D α F).hom
      (res (phiXO D α) _ q ((resI0Equiv D s K q F hF).symm (res (i0 D s) _ q x)))) = _
    rw [hx, CohColim.push_apply]
  rw [e, Gabber.res_comp_mk₀, res_comp, Gabber.res_comp_mk₀, Gabber.res_comp_mk₀, res_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  exact ⟨_, inferInstance, rfl⟩

end WeilConjectures.HigherDirectImage.Curve
end

end
