-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:58.435153+00:00
-- url     : https://prove2.me/submissions/70b525c3-4750-4417-b1f2-195f39ccd084

import Mathlib
import Theorems.hex_12.hex_5f.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The abstract derived base change map on a complex, composed with a comparison map -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (I : CochainComplex.Plus A) (M : CochainComplex.Plus B)
    (ρ : L₁.mapCochainComplexPlus.obj I ⟶ M) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj I)) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj I)) ≫
          P'.rightDerivedFunctorPlus.map
            ((pullFactors L₁).hom.app ((HomotopyCategory.Plus.quotient A).obj I) ≫
              DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient B).map ρ)) =
      (pullFactors L₂).hom.app
          (P.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj I)) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj I))
            (Y := P'.mapCochainComplexPlus.obj M)
            (ObjectProperty.homMk
                (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj I))
                (Y := P'.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj I))
                ((NatTrans.mapHomologicalComplex
                  ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app I.obj) ≫
              P'.mapCochainComplexPlus.map ρ)) ≫
          P'.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient B).obj M) := by
  have hn : P'.rightDerivedFunctorPlusUnit.app
        (L₁.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj I)) ≫
      P'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient B).map ρ)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
        (P'.mapCochainComplexPlus.map ρ)) ≫
      P'.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient B).obj M) :=
    (P'.rightDerivedFunctorPlusUnit.naturality ((HomotopyCategory.Plus.quotient B).map ρ)).symm
  rw [reassoc_of% (exactLeftDerivedBaseChange_fac_app_quotient adj₁ adj₂ ε I),
    ← Functor.map_comp, Iso.inv_hom_id_app_assoc, hn, ← Functor.map_comp_assoc,
    ← Functor.map_comp]

end WeilConjectures.Homological
end

end
