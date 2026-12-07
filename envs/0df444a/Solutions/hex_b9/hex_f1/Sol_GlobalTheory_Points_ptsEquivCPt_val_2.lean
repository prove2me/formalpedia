-- Prove2me | solution 2 for GlobalTheory.Points.ptsEquivCPt_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:49.643588+00:00
-- url     : https://prove2.me/submissions/96458146-048b-47ac-9fa7-f06891cb8774

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm.R
variable {X : Scheme.{0}}
theorem solution (p : X ⟶ Sp ℂ) [LocallyOfFiniteType p] (x : Pts p) :
    (ptsEquivCPt p x).1 = x.1 (IsLocalRing.closedPoint ℂ) := by 
  rfl
