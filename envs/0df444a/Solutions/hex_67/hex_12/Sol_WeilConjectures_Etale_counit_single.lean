-- Prove2me | solution 1 for WeilConjectures.Etale.counit_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:27.20065+00:00
-- url     : https://prove2.me/submissions/65445a96-3674-458f-9f66-a2fac7363526

import Mathlib
import Theorems.hex_a2.hex_d2.Thm_WeilConjectures_Homological_exactDerivedAdjunction_counit_Q
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.counit_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactDerivedAdjunction_counit_Q mapDerivedCategorySingleFunctor_hom_app)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstrait

private lemma counit_chase {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}
    (a : L ⊣ R) {Y Z : B} (e : Y ≅ Z) {W : A} (e' : W ≅ R.obj Z) {V : B} (e'' : V ≅ L.obj (R.obj Z)) :
    a.counit.app Y = L.map (R.map e.hom ≫ e'.inv) ≫ (L.map e'.hom ≫ e''.inv) ≫ e''.hom ≫ a.counit.app Z ≫ e.inv := by
  have h := a.counit.naturality e.hom
  simp only [Functor.comp_map, Functor.id_map] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← L.map_comp_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id, reassoc_of% h, e.hom_inv_id,
    Category.comp_id]

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

set_option backward.isDefEq.respectTransparency.types false in
/-- The counit of the derived adjunction of exact functors on objects in a single degree -/
theorem _root_.solution (a : L ⊣ R) (n : ℤ) (Z : B) :
    (exactDerivedAdjunction a).counit.app ((DerivedCategory.singleFunctor B n).obj Z) =
      L.mapDerivedCategory.map ((R.mapDerivedCategorySingleFunctor n).hom.app Z) ≫
        (L.mapDerivedCategorySingleFunctor n).hom.app (R.obj Z) ≫
        (DerivedCategory.singleFunctor B n).map (a.counit.app Z) := by
  let S := (HomologicalComplex.single B (ComplexShape.up ℤ) n).obj Z
  have hc := exactDerivedAdjunction_counit_Q a S
  have hn := L.mapDerivedCategoryFactors.hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) n).hom.app Z)
  simp only [Functor.comp_map] at hn
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  change (exactDerivedAdjunction a).counit.app (DerivedCategory.Q.obj S) =
    L.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app S ≫ DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) n).hom.app Z)) ≫
      (L.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj (R.obj Z)) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℤ) n).hom.app
        (R.obj Z))) ≫
      DerivedCategory.Q.map ((HomologicalComplex.single B (ComplexShape.up ℤ) n).map (a.counit.app Z))
  rw [hc, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  erw [reassoc_of% hn]
  congr 1
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.mapHomologicalComplex_map_f]
  exact counit_chase a _ _ _

end Abstrait

end WeilConjectures.Etale
end

end
