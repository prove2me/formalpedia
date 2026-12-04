-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_constant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:45.161506+00:00
-- url     : https://prove2.me/submissions/075f8fa7-e201-4423-9a1f-1a73eb86f83d

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_98.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKAsm
import Definitions.hex_a2.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLine
import Definitions.hex_e3.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRConst
import Theorems.hex_6e.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTK_radial_constant_of_point_and_line
import Theorems.hex_e5.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_kappa_line_holds
import Theorems.hex_d1.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_kappa_pointwise_holds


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
theorem _root_.solution : GTRConst := GTK.radial_constant_of_point_and_line gauge_kappa_pointwise_holds gauge_kappa_line_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
