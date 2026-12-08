-- Prove2me | solution 3 for WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:37:07.240875+00:00
-- url     : https://prove2.me/submissions/ed65d5f3-3baf-4efc-81a5-3e5299b5f699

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold derivedBaseChange; try unfold exactLeftDerivedBaseChange; try unfold smallEtalePullbackPushforwardAdjunction; first | rfl | ring | abel | norm_num | simp_all | grind)
