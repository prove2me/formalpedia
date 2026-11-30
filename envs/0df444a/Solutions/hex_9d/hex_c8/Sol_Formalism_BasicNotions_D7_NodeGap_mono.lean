-- Prove2me | solution 1 for Formalism.BasicNotions.D7.NodeGap.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:33:43.697119+00:00
-- url     : https://prove2.me/submissions/0a399dc1-def5-4427-ab0a-86b1dc160eb9

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace D7.NodeGap
theorem _root_.solution {D : D7} {h h' : ℝ} (H : D.NodeGap h) (hle : h' ≤ h) : D.NodeGap h' :=
  fun u τ j hj => le_trans hle (H u τ j hj)
end D7.NodeGap
end Formalism.BasicNotions
