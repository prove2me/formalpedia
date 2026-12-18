-- Prove2me | solution 1 for GlobalTheory.T.chain_points_omega_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:16:03.573452+00:00
-- url     : https://prove2.me/submissions/67699543-69de-491f-8eb5-5a26c4a593d5

import Mathlib
import Definitions.hex_07.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOmegaStable
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_d5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOmegaStableStatement
import Theorems.hex_2b.hex_3b.Thm_GlobalTheory_ChainPts_readsOmSt
import Theorems.hex_0c.hex_ba.Thm_GlobalTheory_TriFrame_readsOmSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChainPts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ChainPts.ReadsOmSt := by
  first | exact @GlobalTheory.ChainPts.readsOmSt | exact GlobalTheory.ChainPts.readsOmSt | (intros; apply GlobalTheory.ChainPts.readsOmSt <;> assumption)
end _root_.GlobalTheory.T
