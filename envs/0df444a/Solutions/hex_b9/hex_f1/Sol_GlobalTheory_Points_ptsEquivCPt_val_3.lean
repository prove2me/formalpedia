-- Prove2me | solution 3 for GlobalTheory.Points.ptsEquivCPt_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:56.513753+00:00
-- url     : https://prove2.me/submissions/5d279ef7-7268-4c02-ab9d-9ce92c3e4e51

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ptsEquivCPt; try unfold IsLocalRing.closedPoint; first | rfl | simp_all | ring | omega | grind | aesop)
