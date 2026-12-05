-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedRightAdjunction_counit_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:02.732158+00:00
-- url     : https://prove2.me/submissions/7ae03b99-a4a3-4106-9320-3e19e133c7aa

import Mathlib
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedRightAdjunction_counit_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

/-- The counit of the derived adjunction on objects of the homotopy category -/
theorem _root_.solution (adj : F ⊣ G) (Y : HomotopyCategory.Plus D) :
    (pullPlus F).map (G.rightDerivedFunctorPlusUnit.app Y) ≫
        (exactLeftDerivedRightAdjunction adj).counit.app (DerivedCategory.Plus.Qh.obj Y) =
      (pullFactors F).hom.app (G.mapHomotopyCategoryPlus.obj Y) ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj).counit.app Y) := by
  have := pullPlus_isLeftDerivedFunctor F
  have := pullPlus_comp_rightDerivedFunctorPlus_isLeftDerivedFunctor F G
  have := rightDerivedFunctorPlus_comp_pullPlus_isRightDerivedFunctor F G
  exact Adjunction.derivedε_fac_app (mapHomotopyCategoryPlusAdjunction adj)
    (HomotopyCategory.Plus.quasiIso D) (pullFactors F).hom G.rightDerivedFunctorPlusUnit Y

end WeilConjectures.Homological
end

end
