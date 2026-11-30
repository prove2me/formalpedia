-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TermA_proof_9002f21cb0a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:41.709521+00:00
-- url     : https://prove2.me/submissions/8c3a6ed4-ef6b-4778-8d3d-e762d15e9957

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_33.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TermA
theorem _root_.solution : TermA.Statement := by
  intro d S hI9 u hu
  exact mul_nonneg S.vol_pos.le (hI9 u hu).1
end TermA
end GroundTheory.Heights₂.Heights.TheoremB
