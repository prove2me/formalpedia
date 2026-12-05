-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerivedPostExactNatIso_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:47.364359+00:00
-- url     : https://prove2.me/submissions/fca420c0-b222-4ae3-9f62-1b880dacb2aa

import Mathlib
import Theorems.hex_85.hex_6e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedCompositionNatIso_fac
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerivedPostExactNatIso_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [EnoughInjectives A]

variable [EnoughInjectives B]

/-- The unit of a derived composite with an exact functor -/
theorem _root_.solution (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPostExactNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        (pullFactors G).inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        (pullPlus G).map (F.rightDerivedFunctorPlusUnit.app K) := by
  have hc := rightDerivedCompositionNatIso_fac F G K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id] at hc
  have hn := (rightDerivedExactNatIso G).hom.naturality
    (F.rightDerivedFunctorPlusUnit.app K)
  change G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (rightDerivedExactNatIso G).hom.app
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) =
    (rightDerivedExactNatIso G).hom.app
        (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K)) ≫
      (pullPlus G).map (F.rightDerivedFunctorPlusUnit.app K) at hn

  change (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) ≫
      (rightDerivedExactNatIso G).hom.app
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) = _
  rw [reassoc_of% hc, hn,
    reassoc_of% (rightDerivedExactNatIso_unit G (F.mapHomotopyCategoryPlus.obj K))]

end WeilConjectures.PoincareDuality.TraceFK
end

end
