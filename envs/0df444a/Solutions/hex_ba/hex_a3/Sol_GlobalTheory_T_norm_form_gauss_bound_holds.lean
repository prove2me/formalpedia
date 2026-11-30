-- Prove2me | solution 1 for GlobalTheory.T.norm_form_gauss_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:17.374392+00:00
-- url     : https://prove2.me/submissions/6c5a5cf3-6526-4a40-8845-caf485b661a5

import Mathlib
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormFormGaussBoundHolds
import Mathlib
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_81.hex_71.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormFormGaussBoundHoldsStatement
import Theorems.hex_d1.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_normFormGaussBound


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.HilbertSamuel.NormFormGaussBound.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.normFormGaussBound | exact GlobalTheory.CompanionTheory.Ar.Giv.normFormGaussBound | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.normFormGaussBound <;> assumption)
end _root_.GlobalTheory.T
