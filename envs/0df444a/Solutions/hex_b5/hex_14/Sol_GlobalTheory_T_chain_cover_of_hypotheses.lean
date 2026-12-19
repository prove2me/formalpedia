-- Prove2me | solution 1 for GlobalTheory.T.chain_cover_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:06:22.5024+00:00
-- url     : https://prove2.me/submissions/32d5f5e7-1af9-428f-be8d-c3c8aea817c7

import Mathlib
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfHyp
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_9d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfPrintedResultsStatement
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_ChainPts_Cover_chainCoverSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ChainPts
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → GlobalTheory.ChainPts.ChainCoverSt := by
  first | exact @GlobalTheory.ChainPts.Cover.chainCoverSt | exact GlobalTheory.ChainPts.Cover.chainCoverSt | (intros; apply GlobalTheory.ChainPts.Cover.chainCoverSt <;> assumption)
end _root_.GlobalTheory.T
