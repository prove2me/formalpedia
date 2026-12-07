-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ParallelComponents.Comparison.pulledAugmentation_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:18:45.240702+00:00
-- url     : https://prove2.me/submissions/13e16670-acf5-4c43-87c3-f4ae75925b17

import Mathlib
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ParallelComponents.Comparison.pulledAugmentation_coefficient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoA WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB

set_option Elab.async false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

variable {X Y : Scheme.{0}}
  (f : Y ⟶ X)
  [IsFinite f]
  (b : Aut Y)
  (F H : SmallEtaleAbelianSheaf Y)
  (v : (smallEtalePullback b.hom).obj F ⟶ H)

omit [IsFinite f] in

/-- The pulled-back Godement augmentation is natural in the coefficient -/
theorem _root_.solution :
    ((smallEtalePullback b.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Godement.Normalized.augmentationPlus Y F).hom ≫ Godement.pulledBaseChange b.hom F ≫
      extendMap ((Godement.Normalized.complexFunctor Y).map v) ComplexShape.embeddingUpNat =
    ((smallEtalePullback b.hom).mapCochainComplexSingleFunctor 0).hom.app F ≫
      (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map v ≫
      (Godement.Normalized.augmentationPlus Y H).hom := by
  have he := Godement.pulledNormalizedAugmentation_extended_square b.hom F
  have hc := congrArg (fun z => z.hom) (Godement.pulledNormalizedAugmentation_compare b.hom F)
  have hn := congrArg (fun z => z.hom) (Godement.Normalized.augmentationPlus_coefficient_naturality Y v)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hc hn
  have hb : ((smallEtalePullback b.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Godement.Normalized.augmentationPlus Y F).hom =
      ((smallEtalePullback b.hom).mapCochainComplexSingleFunctor 0).hom.app F ≫
        (Godement.pulledNormalizedAugmentationPlus b.hom F).hom ≫
        (mapExtendIso (smallEtalePullback b.hom) (Godement.Normalized.complex Y F)).inv := by
    rw [he, Iso.hom_inv_id_app_assoc]
  rw [hb]
  simp only [Godement.pulledBaseChange, Category.assoc, Iso.inv_hom_id_assoc]
  have hc' : (Godement.pulledNormalizedAugmentationPlus b.hom F).hom ≫
      extendMap (Godement.normalizedComplexBaseChange b.hom F) ComplexShape.embeddingUpNat =
      (Godement.Normalized.augmentationPlus Y ((smallEtalePullback b.hom).obj F)).hom := hc
  have hn' : (Godement.Normalized.augmentationPlus Y ((smallEtalePullback b.hom).obj F)).hom ≫
      extendMap ((Godement.Normalized.complexFunctor Y).map v) ComplexShape.embeddingUpNat =
      (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map v ≫
        (Godement.Normalized.augmentationPlus Y H).hom := hn.symm
  rw [reassoc_of% hc', hn']

end WeilConjectures.CurveTrace.ParallelComponents.Comparison
end

end
