-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.integralClosureRank_and_residueTrdegLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:50:36.17074+00:00
-- url     : https://prove2.me/submissions/2e6b470b-1bb2-4b8c-81de-109aa81a003c

import Definitions.hex_e1.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfSplitMode
import Definitions.hex_c5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroGlobalHolds
import Definitions.hex_0f.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUG
import Definitions.hex_ee.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralClosureRankAndResidueTrdegLe
import Theorems.hex_da.hex_84.Thm_Formalism_L2_SG_LsDatumA_modSide0G
import Theorems.hex_1f.hex_2d.Thm_Formalism_L2_SG_LsDatumA_modSideUG
import Theorems.hex_8c.hex_10.Thm_Formalism_L2_SG_LsDatumA_globalCount_of_split_mode


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.ThinScalesBound.T2 D := globalCount_of_split_mode D modSide0G modSideUG
end Formalism.L2.SG.LsDatumA
