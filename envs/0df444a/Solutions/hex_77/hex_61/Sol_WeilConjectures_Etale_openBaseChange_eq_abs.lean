-- Prove2me | solution 1 for WeilConjectures.Etale.openBaseChange_eq_abs
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:20.28516+00:00
-- url     : https://prove2.me/submissions/ef8c9af8-2d50-4561-9064-a5c3cca90e52

import Mathlib
import Theorems.hex_85.hex_6e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedCompositionNatIso_fac
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_7c.hex_ee.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPostExactNatIso_unit
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_61.hex_71.Thm_WeilConjectures_Etale_exactBaseChange_fac_app_abs
import Theorems.hex_4a.hex_a5.Thm_WeilConjectures_Homological_mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openBaseChange_eq_abs`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso rightDerivedPostExactNatIso rightDerivedExactNatIso_unit rightDerivedPostExactNatIso_unit rightDerivedCompositionNatIso_fac)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_hom_app_quotient mapHomotopyCategoryPlusCompIso_inv_app_quotient)


namespace WeilConjectures.Homological

section MateUnit

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}

end MateUnit

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

section Aux

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

private theorem mapHomotopyCategoryPlusIso_hom_app_quotient' {F G : A ⥤ B} [F.Additive]
    [G.Additive] (a : F ≅ G) (L : CochainComplex.Plus A) :
    ((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
        Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app
          ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient B).map
        (X := F.mapCochainComplexPlus.obj L) (Y := G.mapCochainComplexPlus.obj L)
        (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app
          L.obj)) := by
  rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mapHomotopyCategoryPlusCompIso_hom_app_quotient, ← Functor.map_comp]
  congr 1
  ext n
  simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
    HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Iso.trans_hom, NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app]
  erw [Category.id_comp, Category.id_comp]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]

@[reassoc]
private theorem rightDerivedOfNatIso_fac_app' {F G : A ⥤ B} [F.Additive] [G.Additive] (a : F ≅ G)
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          (((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
            Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app K) ≫
        G.rightDerivedFunctorPlusUnit.app K := by
  dsimp only [rightDerivedOfNatIso]
  exact Functor.rightDerivedNatTrans_app _ _ F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) _ K

variable [EnoughInjectives B]

@[reassoc]
private theorem rightDerivedCompositionNatIso_fac_app' (F : A ⥤ B) (G : B ⥤ C) [F.Additive]
    [G.Additive] [F.PreservesInjectiveObjects] (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have h := rightDerivedCompositionNatIso_fac F G K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Category.comp_id,
    Category.id_comp] at h
  exact h

end Aux

section Faisceaux

variable {P X V Y : Scheme.{0}}
  (jP : P ⟶ X)
  [IsOpenImmersion jP]
  (jV : V ⟶ Y)
  [IsOpenImmersion jV]

end Faisceaux

section Abstrait

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {F : A ⥤ B} {J : B ⥤ D} {I : A ⥤ C} {G : C ⥤ D} {RI : C ⥤ A} {RJ : D ⥤ B}
  [F.Additive] [J.Additive] [I.Additive] [G.Additive] [RI.Additive] [RJ.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects] [RI.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]
  (adjI : I ⊣ RI) (adjJ : J ⊣ RJ) (ε : RI ⋙ F ≅ G ⋙ RJ) (a : F ⋙ J ≅ I ⋙ G)

/-- Abstract form of the derived open base change isomorphism -/
theorem _root_.solution (ha : (mateEquiv adjI adjJ).symm ε.hom = a.hom) :
    ((rightDerivedPostExactNatIso F J).symm ≪≫ rightDerivedOfNatIso a ≪≫
        rightDerivedCompositionNatIso I G ≪≫
        Functor.isoWhiskerRight (rightDerivedExactNatIso I) G.rightDerivedFunctorPlus).hom =
      (mateEquiv (exactLeftDerivedRightAdjunction adjI)
        (exactLeftDerivedRightAdjunction adjJ)).symm (rightDerivedExchange ε).hom := by
  rw [← cancel_epi (rightDerivedPostExactNatIso F J).hom]
  apply Functor.rightDerived_ext (F ⋙ J).rightDerivedFunctorPlus
    (F ⋙ J).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso _)
  refine NatTrans.ext (funext fun K ↦ ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.hom_inv_id_app_assoc]
  rw [rightDerivedOfNatIso_fac_app'_assoc, rightDerivedCompositionNatIso_fac_app'_assoc,
    ← CategoryTheory.Functor.map_comp, rightDerivedExactNatIso_unit,
    reassoc_of% (rightDerivedPostExactNatIso_unit F J ((HomotopyCategory.Plus.quotient A).obj L)),
    exactBaseChange_fac_app_abs adjI adjJ ε, Iso.inv_hom_id_app_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  congr 2
  rw [mapHomotopyCategoryPlusIso_hom_app_quotient', mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient, ← Functor.map_comp,
    ← Functor.map_comp, ha]
  congr 1
  ext n
  simp
  erw [Category.comp_id, Category.id_comp]

end Abstrait

variable {P X V Y : Scheme.{0}}
  (jP : P ⟶ X)
  [IsOpenImmersion jP]
  (jV : V ⟶ Y)
  [IsOpenImmersion jV]

end WeilConjectures.Etale
end

end
