-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.packing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T04:46:09.307436+00:00
-- url     : https://prove2.me/submissions/95e30b45-f6a1-4937-a1d4-3e7dee769654

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_48.hex_08.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_PullRatiosAlgebraic
import Definitions.hex_e3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PackingAlt
import Theorems.hex_68.hex_46.Thm_MultiProjectiveCoordinates_packing_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution : PackingStatement := MultiProjectiveCoordinates.packing_statement
end GlobalTheory.CompanionTheory.Ar.Small
