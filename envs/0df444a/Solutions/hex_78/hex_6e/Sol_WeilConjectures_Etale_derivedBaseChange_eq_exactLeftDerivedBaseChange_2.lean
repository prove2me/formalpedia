-- Prove2me | solution 2 for WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:28:18.419067+00:00
-- url     : https://prove2.me/submissions/88fa3272-602f-4fa8-9ce8-f539804dbc63

import Mathlib
import Definitions.hex_b3.hex_6e.Def_WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeComplex_preservesInjective

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
theorem solution (w : g' ≫ f = f' ≫ g) :
    derivedBaseChange w =
      exactLeftDerivedBaseChange (smallEtalePullbackPushforwardAdjunction g')
        (smallEtalePullbackPushforwardAdjunction g) (smallEtalePushforwardExchange w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
