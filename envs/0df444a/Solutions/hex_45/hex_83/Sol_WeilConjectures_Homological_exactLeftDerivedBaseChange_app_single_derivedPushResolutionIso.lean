-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:59.776253+00:00
-- url     : https://prove2.me/submissions/9693b3a2-59f5-44a1-b37e-bf093432dce1

import Mathlib
import Theorems.hex_69.hex_34.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app_single_resolution
import Theorems.hex_a6.hex_6f.Thm_WeilConjectures_Homological_rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus exactPlusSingleNatIso derivedPushResolutionIso)

namespace WeilConjectures.Homological

section Homologie

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Homologie

section Resolution

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- The abstract derived base change map at $X[0]$ through the resolution isomorphisms -/
theorem _root_.solution :
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X) ≫
          (derivedPushResolutionIso P' R').hom =
      (pullPlus L₂).map (derivedPushResolutionIso P R).hom ≫
        (pullQIso L₂ (P.mapCochainComplexPlus.obj (resolutionPlus R))).hom ≫
          DerivedCategory.Plus.Q.map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))
            (Y := P'.mapCochainComplexPlus.obj (resolutionPlus R'))
            (ObjectProperty.homMk
                (X := L₂.mapCochainComplexPlus.obj
                  (P.mapCochainComplexPlus.obj (resolutionPlus R)))
                (Y := P'.mapCochainComplexPlus.obj
                  (L₁.mapCochainComplexPlus.obj (resolutionPlus R)))
                ((NatTrans.mapHomologicalComplex
                  ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app
                    (resolutionPlus R).obj) ≫
              P'.mapCochainComplexPlus.map (resolutionPlusComparison L₁ R R' ψ)) := by
  have h := exactLeftDerivedBaseChange_fac_app_single_resolution adj₁ adj₂ ε R R' ψ hψ
  have hdu := rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom P R
  have hdu' := rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom P' R'
  have hinv : P.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R)) ≫
        P.rightDerivedFunctorPlus.map (inv (toResolutionPlus R)) =
      (derivedPushResolutionIso P R).inv :=
    (Iso.comp_hom_eq_id _).mp (by rw [Category.assoc]; exact hdu)
  rw [← cancel_epi ((pullPlus L₂).map (derivedPushResolutionIso P R).inv),
    Iso.map_inv_hom_id_assoc, ← hinv, Functor.map_comp, Category.assoc]
  calc _ = (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) ≫
        (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (inv (toResolutionPlus R))) ≫
          (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map
                ((exactPlusSingleNatIso L₁ 0).hom.app X ≫ toResolutionPlus R') ≫
              P'.rightDerivedFunctorPlus.map (inv (toResolutionPlus R')) ≫
                (derivedPushResolutionIso P' R').hom := by
        rw [Functor.map_comp P'.rightDerivedFunctorPlus _ (toResolutionPlus R'), Category.assoc,
          ← P'.rightDerivedFunctorPlus.map_comp_assoc (toResolutionPlus R'), IsIso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
    _ = _ := by
        rw [reassoc_of% h]
        erw [hdu', Category.comp_id]
        rfl

end Resolution

end WeilConjectures.Homological
end

end
