-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:41:01.877072+00:00
-- url     : https://prove2.me/submissions/8811d7af-0835-4a74-a068-2a72a8040464

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Definitions.hex_4e.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvScal
import Definitions.hex_f5.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
import Definitions.hex_a1.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTop
import Definitions.hex_11.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvFinal
import Theorems.hex_68.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_polynomial_holds
import Theorems.hex_73.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_block_form_holds
import Theorems.hex_b5.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_radial_torus_holds
import Theorems.hex_85.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCCurvId_of_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTCCurvId :=
  gTCCurvId_of_cut curvature_polynomial_holds curvature_radial_torus_holds curvature_block_form_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
