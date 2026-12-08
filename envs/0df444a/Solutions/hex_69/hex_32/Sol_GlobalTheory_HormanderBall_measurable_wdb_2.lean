-- Prove2me | solution 2 for GlobalTheory.HormanderBall.measurable_wdb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:25:53.727511+00:00
-- url     : https://prove2.me/submissions/bf9d1d32-5d54-4321-af30-f760ca70c367

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustionStatement
import Definitions.hex_69.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HormanderEstimateOnBallConstLeviBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.HormanderBall
open ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem solution (n : ℕ) (j : Fin n) (g : V n → ℂ) : Measurable (wdb n j g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold wdb; first | fun_prop | continuity | measurability | simp_all | aesop)
