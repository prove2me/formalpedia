-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:02.913739+00:00
-- url     : https://prove2.me/submissions/e0bbd2fc-a37e-45e4-914d-d5a985029a4f

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Theorems.hex_0d.hex_48.Thm_WeilConjectures_Homological_exactPlusResolution_augmentation_square_of_comparison

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_resolution`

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

/-- The abstract derived base change map on an object in degree zero, read on resolutions -/
theorem _root_.solution :
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        P'.rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso L₁ 0).hom.app X ≫ toResolutionPlus R') =
      (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (toResolutionPlus R)) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
            (DerivedCategory.Plus.Q.obj (resolutionPlus R)) ≫
          P'.rightDerivedFunctorPlus.map
            ((pullQIso L₁ (resolutionPlus R)).hom ≫
              DerivedCategory.Plus.Q.map (resolutionPlusComparison L₁ R R' ψ)) := by
  have hn := (exactLeftDerivedBaseChange adj₁ adj₂ ε).naturality (toResolutionPlus R)
  dsimp only [Functor.comp_map] at hn
  rw [exactPlusResolution_augmentation_square_of_comparison L₁ R R' ψ hψ, Functor.map_comp,
    ← Category.assoc, ← hn, Category.assoc]

end Resolution

end WeilConjectures.Homological
end

end
