-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_locality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:58.357666+00:00
-- url     : https://prove2.me/submissions/04f6f2db-1db1-4ea6-9d12-2e7e7615d159

import Definitions.hex_57.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalFrame
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds
import Definitions.hex_79.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadT
import Definitions.hex_b8.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocal
import Theorems.hex_d2.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_local_nabla_holds
import Theorems.hex_9e.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCLocal_of_cut
import Theorems.hex_4d.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_local_frame_holds
import Theorems.hex_4f.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_local_nabla_holds
import Theorems.hex_37.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_torus_local_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTCLocal := gTCLocal_of_cut radial_torus_local_holds local_nabla_holds local_frame_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
