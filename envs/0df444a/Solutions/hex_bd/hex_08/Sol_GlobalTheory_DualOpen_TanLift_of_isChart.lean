-- Prove2me | solution 1 for GlobalTheory.DualOpen.TanLift.of_isChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:46.895994+00:00
-- url     : https://prove2.me/submissions/0dae3c07-a0c4-439f-a54f-f3bde3233004

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Theorems.hex_10.hex_f3.Thm_GlobalTheory_DualOpen_dnFst_surjective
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
namespace TanLift
theorem _root_.solution (h : IsChart A M) : TanLift A M := fun k _ _ N hN u₀ h₀ ↦
  lift_of_chartAt _ (dnFst k) (dnFst_surjective k) N (h.chart _ N hN) u₀ h₀
end TanLift
end GlobalTheory.DualOpen
