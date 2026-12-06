-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mappedExtResolution_presentation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:37.18545+00:00
-- url     : https://prove2.me/submissions/8ef0ac1c-b6d5-48ea-8ca6-52554eb58253

import Mathlib
import Definitions.hex_75.hex_31.Def_WeilConjectures_CurveTrace_ExactFunctorCocycleFactorsDerived
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_97.hex_a9.Def_WeilConjectures_CurveTrace_ShiftedConjugationSquare
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition
import Theorems.hex_13.hex_67.Thm_WeilConjectures_CurveTrace_exactFunctorResolution_augmentation_square

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.mappedExtResolution_presentation`

The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR) and Section 13.18 (Tag 013G). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w w' u u' v v' t t'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D] [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects] {X Y : C} (R : InjectiveResolution Y) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

/-- **Ext through mapped injective resolutions** (Stacks 06XR, 013G): for an exact functor `F` preserving injectives,
the image under `F` of the class of a cocycle `x` with values in an injective resolution `R`, followed by the
identification of `F(R)` with an injective resolution of `F Y`, is the image of `x`. -/
theorem _root_.solution :
    ((R.extEquivCohomologyClass.symm (.mk x)).mapExactFunctor F).hom ≫
        ((DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
          DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι' ≫
          DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom)⟦(n : ℤ)⟧' =
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ShiftedHom.map
          (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
          DerivedCategory.Q := by
  have hu := exactFunctorResolution_augmentation_square F R
  have hs := shifted_conjugation_square F.mapDerivedCategory
    (R.extEquivCohomologyClass.symm (.mk x)).hom
    ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι')
    ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q)
    (extResolutionCocycle_presentation R x)
    ((F.mapDerivedCategorySingleFunctor 0).app X) ((F.mapDerivedCategorySingleFunctor 0).app Y)
    ((DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι' ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom)
    (F.mapDerivedCategoryFactors.hom.app R.cochainComplex) hu
  simp only [Iso.app_inv, Iso.app_hom] at hs
  rw [← Ext.mapExactFunctor_hom] at hs
  rw [shifted_map_precomp] at hs
  simp only [Category.assoc] at hs
  rw [hs]
  exact (exactFunctorCocycle_derived_factor F (Cocycle.equivHomShift.symm x)).symm

end WeilConjectures.CurveTrace
