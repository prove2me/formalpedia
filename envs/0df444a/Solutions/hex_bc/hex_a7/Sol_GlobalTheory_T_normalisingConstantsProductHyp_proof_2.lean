-- Prove2me | solution 2 for GlobalTheory.T.normalisingConstantsProductHyp_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:45.555485+00:00
-- url     : https://prove2.me/submissions/c9568cbf-6420-4e8d-a566-5088367e2997

import Mathlib
import Definitions.hex_90.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisingConstantsProductHypProof
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisingConstantsProductHypProofStatement
import Theorems.hex_cd.hex_79.Thm_GlobalTheory_LocalConst_constC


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
theorem _root_.solution : GlobalTheory.TypeAsm.ConstC := by
  first | exact @GlobalTheory.LocalConst.constC | exact GlobalTheory.LocalConst.constC | (intros; apply GlobalTheory.LocalConst.constC <;> assumption)
end _root_.GlobalTheory.T
