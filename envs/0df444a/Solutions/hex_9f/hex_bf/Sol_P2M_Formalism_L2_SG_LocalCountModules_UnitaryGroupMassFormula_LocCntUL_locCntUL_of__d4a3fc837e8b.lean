-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_locCntUL_of__d4a3fc837e8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:33.40429+00:00
-- url     : https://prove2.me/submissions/1403eaa1-4c88-4f91-ac40-b75bdf14b0ab

import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_LocCntULOf
import Definitions.hex_32.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_CornerU
import Definitions.hex_b6.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_Partial
import Theorems.hex_3b.hex_6b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_cornerU_holds
import Theorems.hex_32.hex_51.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_locCntUL_of
import Theorems.hex_23.hex_fb.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_mbeU_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
theorem _root_.solution
    (h1 : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n, ThetaMbeU M r n false)) : Formalism.L2.SG.LocalCountModules.LocCntUL.LocCntUL :=
  locCntUL_of h1 (fun _ _ _ _ _ _ _ _ _ M _ r => mbeU_holds M r)
    (fun _ _ _ _ _ _ _ _ _ M _ r => cornerU_holds M r)
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
