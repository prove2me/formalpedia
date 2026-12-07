-- Prove2me | solution 1 for WeilConjectures.CurveTrace.homotopyPullback_strict_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:02.776373+00:00
-- url     : https://prove2.me/submissions/4dd34472-19e1-46ad-8fc5-d6d676394ca8

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.homotopyPullback_strict_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem mapHomotopyPlusComp_refl_inv (K : CochainComplex.Plus C) :
    ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).app
      ((HomotopyCategory.Plus.quotient C).obj K)).inv =
        𝟙 ((F ⋙ G).mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj K)) := by
  ext : 1
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).app K.obj).inv =
    𝟙 _
  rw [mapComplexComp_refl_inv, CategoryTheory.Functor.map_id]

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S ⟶ T ⋙ R) (K : CochainComplex.Plus C) (L H : CochainComplex.Plus D)
  (e : T.mapCochainComplexPlus.obj K ≅ L) (b : L ⟶ H)

/-- Comparison of a natural transformation on bounded-below homotopy categories with a strict pullback map -/
theorem _root_.solution :
    (DerivedResolution.mapHomotopyPlus α).app ((HomotopyCategory.Plus.quotient C).obj K) ≫
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (T ⋙ R))).app
        ((HomotopyCategory.Plus.quotient C).obj K)).inv ≫
      R.mapHomotopyCategoryPlus.map
        ((functorHomotopyPlusIso T K).hom ≫ (HomotopyCategory.Plus.quotient D).map e.hom) ≫
      R.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient D).map b) ≫
      (functorHomotopyPlusIso R H).hom =
    (functorHomotopyPlusIso S K).hom ≫ (HomotopyCategory.Plus.quotient E).map
      (strictPullbackMap S T R α K L H e b) := by
  simp only [mapHomotopyPlusComp_refl_inv, functorHomotopyPlusIso_hom,
    Category.id_comp, Category.comp_id]
  ext : 1
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K.obj) ≫
      (R.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map e.hom.hom) ≫
      (R.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map b.hom) =
    (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
      (strictPullbackMap S T R α K L H e b).hom
  simp only [Functor.mapHomotopyCategory_map, strictPullbackMap,
    mapComplexComp_refl_inv, ObjectProperty.homMk, Functor.map_id, Category.id_comp,
    Category.comp_id, Functor.map_comp]

end WeilConjectures.CurveTrace
end

end
