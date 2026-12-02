-- Prove2me | solution 2 for Formalism.L2.SG.LocalCountModules.localCountZeroLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:36.689573+00:00
-- url     : https://prove2.me/submissions/0f8a2a65-a853-46cb-876b-16d9c96990bc

import Definitions.hex_6e.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleL
import Definitions.hex_b5.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_FwdEx
import Definitions.hex_5e.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroLocalHolds
import Theorems.hex_49.hex_42.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_fwdEx
import Theorems.hex_a7.hex_5d.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_locCnt0L_of_fwd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules
namespace Formalism.L2.SG.LocalCountModules
theorem _root_.solution : Formalism.L2.SG.LocalCountModules.LocCnt0L.LocCnt0L :=
  Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.locCnt0L_of_fwd Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.fwdEx
end Formalism.L2.SG.LocalCountModules
