-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_single_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:51.017034+00:00
-- url     : https://prove2.me/submissions/8b125a8d-68ab-4b24-a3ac-c7b8d8566c61

import Mathlib
import Theorems.hex_5d.hex_12.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_app_single_resolution
import Theorems.hex_95.hex_17.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app_quotient_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_single_resolution`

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
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section Carre

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Carre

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

/-- The abstract derived base change map on a resolution, through the derived units -/
theorem _root_.solution :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) ≫
        (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (inv (toResolutionPlus R))) ≫
          (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map
              ((exactPlusSingleNatIso L₁ 0).hom.app X ≫ toResolutionPlus R') =
      (pullFactors L₂).hom.app (P.mapHomotopyCategoryPlus.obj
          ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map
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
              P'.mapCochainComplexPlus.map (resolutionPlusComparison L₁ R R' ψ))) ≫
          P'.rightDerivedFunctorPlusUnit.app
            ((HomotopyCategory.Plus.quotient B).obj (resolutionPlus R')) := by
  have hs : (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (inv (toResolutionPlus R))) ≫
      (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (toResolutionPlus R)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, IsIso.inv_hom_id]
    simp
  rw [exactLeftDerivedBaseChange_app_single_resolution adj₁ adj₂ ε R R' ψ hψ, reassoc_of% hs]
  exact exactLeftDerivedBaseChange_fac_app_quotient_comp adj₁ adj₂ ε (resolutionPlus R)
    (resolutionPlus R') (resolutionPlusComparison L₁ R R' ψ)

end Resolution

end WeilConjectures.Homological
end

end
