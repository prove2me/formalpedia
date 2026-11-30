-- Prove2me | solution 1 for GlobalTheory.T.model_points_integrable_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:35.623379+00:00
-- url     : https://prove2.me/submissions/9ebc78e6-99a9-49e0-bd6e-089933121ab3

import Mathlib
import Definitions.hex_34.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelPointsIntegrableStatementHolds
import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_56.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelPointsIntegrableStatementHoldsStatement
import Theorems.hex_6b.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Giv_modelPtsIntegrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.LowerBoundFree.ModelPtsIntegrable.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.modelPtsIntegrable | exact GlobalTheory.CompanionTheory.Ar.Giv.modelPtsIntegrable | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.modelPtsIntegrable <;> assumption)
end _root_.GlobalTheory.T
