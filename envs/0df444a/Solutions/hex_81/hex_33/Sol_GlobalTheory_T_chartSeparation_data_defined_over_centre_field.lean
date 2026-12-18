-- Prove2me | solution 1 for GlobalTheory.T.chartSeparation_data_defined_over_centre_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:13:56.401777+00:00
-- url     : https://prove2.me/submissions/d6b761c2-f934-44ba-9e36-88e29bb7d8b2

import Mathlib
import Definitions.hex_2d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreField
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreFieldStatement
import Theorems.hex_ba.hex_5f.Thm_GlobalTheory_Poinc_Sep_sepSt
import Theorems.hex_09.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_ChPt_sepSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Poinc.Sep.SepSt := by
  first | exact @GlobalTheory.Poinc.Sep.sepSt | exact GlobalTheory.Poinc.Sep.sepSt | (intros; apply GlobalTheory.Poinc.Sep.sepSt <;> assumption)
end _root_.GlobalTheory.T
