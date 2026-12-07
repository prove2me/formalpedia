-- Prove2me | solution 1 for GlobalTheory.T.jetTableBound_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:50:41.887084+00:00
-- url     : https://prove2.me/submissions/193e9a32-cf91-467f-a577-c430c9bf55ce

import Mathlib
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundSplitPrime
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_8d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundSplitPrimeStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_73.hex_95.Thm_GlobalTheory_AtG_jetSplitAmb_holds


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
theorem _root_.solution : GlobalTheory.AtG.JetSplitAmb := by
  first | exact @GlobalTheory.AtG.jetSplitAmb_holds | exact GlobalTheory.AtG.jetSplitAmb_holds | (intros; apply GlobalTheory.AtG.jetSplitAmb_holds <;> assumption)
end _root_.GlobalTheory.T
