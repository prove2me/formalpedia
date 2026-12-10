-- Prove2me | solution 1 for Formalism.L2.SG.Closed.CutLeavesDeep_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:43.911882+00:00
-- url     : https://prove2.me/submissions/b7cde899-6c85-4b47-a6db-4aab6c95debd

import Definitions.hex_3a.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCut
import Definitions.hex_92.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIF
import Definitions.hex_79.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CutLeavesDeepOutright
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6f.hex_06.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_betaInt_holds
import Theorems.hex_06.hex_dc.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_cutLeavesDeep_of_betaInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.Pf.Coef.CutLeavesDeep D := Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.cutLeavesDeep_of_betaInt D
  (fun _ _ _ u u' F0 what₂ => Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.betaInt_holds _ u u' F0 what₂)
end Formalism.L2.SG.Closed
