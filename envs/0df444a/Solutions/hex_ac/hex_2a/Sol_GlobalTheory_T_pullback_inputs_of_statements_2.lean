-- Prove2me | solution 2 for GlobalTheory.T.pullback_inputs_of_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:26:40.928838+00:00
-- url     : https://prove2.me/submissions/65e090a3-6b6b-4769-82fa-a40c9a7f3020

import Mathlib
import Definitions.hex_6a.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackInputsOfStatements
import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_49.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackInputsOfStatementsStatement
import Theorems.hex_c0.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Giv_pullbackInputs_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GlobalTheory.CompanionTheory.Ar.PB.Inputs := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses | exact GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.pullbackInputs_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
