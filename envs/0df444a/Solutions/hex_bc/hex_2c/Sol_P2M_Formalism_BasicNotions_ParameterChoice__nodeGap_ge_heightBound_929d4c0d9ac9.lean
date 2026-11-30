-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_heightBound_929d4c0d9ac9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:50:29.431706+00:00
-- url     : https://prove2.me/submissions/2aa1b2b4-730d-493d-ad7e-7e5285626e14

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
namespace ParameterChoice'
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) : D.NodeGap (LevelStarExponents.h0 L) := by
  intro u τ j hj
  rw [D.hcW_b u τ]
  exact (P.nodes_gap τ j hj).1
end ParameterChoice'
end Formalism.BasicNotions
