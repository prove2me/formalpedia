-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.top_normal_form_of_curvature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:26:28.557636+00:00
-- url     : https://prove2.me/submissions/361e88e4-82a5-44e9-8aac-755de6072d57

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Definitions.hex_4e.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvScal
import Definitions.hex_f5.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
import Definitions.hex_a1.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTop
import Definitions.hex_11.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvFinal
import Theorems.hex_68.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_polynomial_holds
import Theorems.hex_23.hex_64.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTRTopNF_of_curvPoly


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
theorem _root_.solution : GTRTopNF := gTRTopNF_of_curvPoly curvature_polynomial_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
