-- Prove2me | solution 1 for GlobalTheory.T.RingChainMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:01.706487+00:00
-- url     : https://prove2.me/submissions/8d3c5a5d-36bf-45b5-8145-560f2f9cadb9

import Mathlib
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_9a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMapStatement
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_JetMap_mapSt
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_RingChain_RingMap_mapSt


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
theorem _root_.solution : GlobalTheory.RingChain.MapSt := by
  first | exact @GlobalTheory.RingChain.RingMap.mapSt | exact GlobalTheory.RingChain.RingMap.mapSt | (intros; apply GlobalTheory.RingChain.RingMap.mapSt <;> assumption)
end _root_.GlobalTheory.T
