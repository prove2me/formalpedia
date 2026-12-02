-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.localCountZeroLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:18:42.362914+00:00
-- url     : https://prove2.me/submissions/dca7557e-2e73-42ef-b873-7ce0db6831c6

import Definitions.hex_6e.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleL
import Definitions.hex_b5.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_FwdEx
import Definitions.hex_5e.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroLocalHolds
import Theorems.hex_a7.hex_5d.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_locCnt0L_of_fwd
import Theorems.hex_49.hex_42.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_fwdEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules
theorem solution : Formalism.L2.SG.LocalCountModules.LocCnt0L.LocCnt0L := by
  first
  | exact (Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.locCnt0L_of_fwd Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.fwdEx)
  | (intros; exact (Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.locCnt0L_of_fwd Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.fwdEx))
  | (apply Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.fwdEx <;> first | assumption | infer_instance)
