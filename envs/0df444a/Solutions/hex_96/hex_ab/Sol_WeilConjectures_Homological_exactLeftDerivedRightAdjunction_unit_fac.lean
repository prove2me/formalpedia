-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedRightAdjunction_unit_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:03.862514+00:00
-- url     : https://prove2.me/submissions/31ace0a7-3ad6-4118-a376-0740f0ccac0a

import Mathlib
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedRightAdjunction_unit_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullFactors)

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

/-- The unit of the derived adjunction on objects of the homotopy category -/
theorem _root_.solution (adj : F ⊣ G) (X : HomotopyCategory.Plus C) :
    (exactLeftDerivedRightAdjunction adj).unit.app (DerivedCategory.Plus.Qh.obj X) ≫
        G.rightDerivedFunctorPlus.map ((pullFactors F).hom.app X) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj).unit.app X) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj X) := by
  have := pullPlus_isLeftDerivedFunctor F
  have := pullPlus_comp_rightDerivedFunctorPlus_isLeftDerivedFunctor F G
  have := rightDerivedFunctorPlus_comp_pullPlus_isRightDerivedFunctor F G
  exact Adjunction.derivedη_fac_app (mapHomotopyCategoryPlusAdjunction adj)
    (HomotopyCategory.Plus.quasiIso C) (pullFactors F).hom G.rightDerivedFunctorPlusUnit X

end WeilConjectures.Homological
end

end
