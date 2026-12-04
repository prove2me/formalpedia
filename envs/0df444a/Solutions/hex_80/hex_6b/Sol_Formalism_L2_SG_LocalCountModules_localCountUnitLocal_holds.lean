-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.localCountUnitLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:33:38.68017+00:00
-- url     : https://prove2.me/submissions/9130fa30-2310-4aea-ba1e-a733b2c297ac

import Definitions.hex_c3.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_PartialA
import Definitions.hex_c8.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_AlgAllHolds
import Definitions.hex_3c.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUL
import Theorems.hex_f9.hex_f5.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_locCntUL_of_alg
import Theorems.hex_74.hex_fb.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_algAll_holds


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
theorem _root_.solution : Formalism.L2.SG.LocalCountModules.LocCntUL.LocCntUL :=
  Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.locCntUL_of_alg Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.algAll_holds
end Formalism.L2.SG.LocalCountModules
