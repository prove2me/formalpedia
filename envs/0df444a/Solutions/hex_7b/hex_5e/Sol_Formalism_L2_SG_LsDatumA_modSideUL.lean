-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.modSideUL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:54:42.298985+00:00
-- url     : https://prove2.me/submissions/5b94597c-543e-4a6c-bee9-5512b78d4188

import Definitions.hex_5e.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroLocalHolds
import Definitions.hex_3c.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUL
import Definitions.hex_38.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ModSideUL
import Theorems.hex_3b.hex_6b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_cornerU_holds
import Theorems.hex_32.hex_51.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_locCntUL_of
import Theorems.hex_23.hex_fb.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_mbeU_holds
import Theorems.hex_0d.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_thetaMbeU_false_of_alg
import Theorems.hex_74.hex_fb.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_algAll_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA

theorem solution : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, ModSideU M r n false) := by
  exact Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.locCntUL_of
    (fun _ _ _ _ _ _ _ _ _ M _ r n => Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.thetaMbeU_false_of_alg Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.algAll_holds M r n)
    (fun _ _ _ _ _ _ _ _ _ M _ r => Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.mbeU_holds M r)
    (fun _ _ _ _ _ _ _ _ _ M _ r => Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.cornerU_holds M r)
