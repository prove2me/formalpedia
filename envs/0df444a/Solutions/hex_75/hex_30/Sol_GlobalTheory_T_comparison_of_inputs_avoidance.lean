-- Prove2me | solution 1 for GlobalTheory.T.comparison_of_inputs_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:35:49.62855+00:00
-- url     : https://prove2.me/submissions/85d051fe-ceb5-41db-a24b-35f8f3e2e9e8

import Mathlib
import Definitions.hex_55.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidance
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_bf.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidanceStatement
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_CompanionTheory_Relay_comparison_of_inputs_avoidance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Inputs → AvoidStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → CmpSt := by
  first | exact @GlobalTheory.CompanionTheory.Relay.comparison_of_inputs_avoidance | exact GlobalTheory.CompanionTheory.Relay.comparison_of_inputs_avoidance | (intros; apply GlobalTheory.CompanionTheory.Relay.comparison_of_inputs_avoidance <;> assumption)
end _root_.GlobalTheory.T
