-- Prove2me | solution 1 for GlobalTheory.T.stokes_limit_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:35:55.192569+00:00
-- url     : https://prove2.me/submissions/6402a4d8-8a57-4e2a-9287-ab7ab364963d

import Mathlib
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_98.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHoldsStatement
import Theorems.hex_1c.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_stokesLimitTVb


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.LowerBoundFree.StokesLimitTVb.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.stokesLimitTVb | exact GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.stokesLimitTVb | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.stokesLimitTVb <;> assumption)
end _root_.GlobalTheory.T
