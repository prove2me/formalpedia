-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_cubic_rank_173dbe658e02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:33.632835+00:00
-- url     : https://prove2.me/submissions/829cfe86-8b90-42bd-a2ab-c43bbd67a78f

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_bc.hex_2c.Thm_P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_heightBound_929d4c0d9ac9
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) :
    D.NodeGap (4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6) :=
  P.nodeGap_ge_heightBound.mono P.h0_ge.2.2.2.2.1
end ParameterChoice'
end Formalism.BasicNotions
