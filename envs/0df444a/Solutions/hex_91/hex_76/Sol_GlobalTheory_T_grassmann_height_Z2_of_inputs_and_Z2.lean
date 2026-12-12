-- Prove2me | solution 1 for GlobalTheory.T.grassmann_height_Z2_of_inputs_and_Z2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:13.900185+00:00
-- url     : https://prove2.me/submissions/3c9cfa60-9532-49d7-9432-2e990398a960

import Mathlib
import Definitions.hex_a6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GrassmannHeightZ2OfInputsAndZ2
import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_ac.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassPush
import Definitions.hex_b3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GrassmannHeightZ2OfInputsAndZ2Statement
import Theorems.hex_28.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_grassmann_height_Z2_of_push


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
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.PB.Inputs → ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → SuccessiveMinimaUpperBound → GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.grassmann_height_Z2_of_push | exact GlobalTheory.CompanionTheory.Ar.Giv.grassmann_height_Z2_of_push | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.grassmann_height_Z2_of_push <;> assumption)
end _root_.GlobalTheory.T
