-- Prove2me | solution 1 for GlobalTheory.DualOpen.SmallLift.of_isChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:28.657595+00:00
-- url     : https://prove2.me/submissions/a4d897ae-19bc-4bba-90a6-466f1227640f

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_DualOpen_lift_of_chartAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen
variable {S : Scheme.{0}}
variable (A : Over S) [GrpObj A] {U : Over S} (M : LB (A ⊗ U).left)
variable {A M}
namespace GlobalTheory.DualOpen
namespace SmallLift
theorem _root_.solution (h : IsChart A M) : SmallLift A M := fun C _ _ e he _ s N hN u₀ h₀ ↦ by
  haveI : Nontrivial (C ⧸ Ideal.span {e}) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact he)
  exact lift_of_chartAt s _ Ideal.Quotient.mk_surjective N (h.chart _ N hN) u₀ h₀
end SmallLift
end GlobalTheory.DualOpen
