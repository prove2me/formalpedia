-- Prove2me | solution 1 for GlobalTheory.T.blow_up_fibre_semilocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:21:12.800711+00:00
-- url     : https://prove2.me/submissions/43314a66-a6c0-42a9-8857-b41047816117

import Mathlib
import Definitions.hex_44.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlowUpFibreSemilocal
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_05.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlowUpFibreSemilocalStatement
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpFibreSemilocal.Statement.{0} := by
  first | exact @GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre.main | exact GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre.main | (intros; apply GlobalTheory.CompanionTheory.CommAlg.BlowUpFibre.main <;> assumption)
end _root_.GlobalTheory.T
