-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_trace_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:58.735563+00:00
-- url     : https://prove2.me/submissions/17e13e38-8f9b-4cbc-8f4c-0119cc8d5d62

import Definitions.hex_6c.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefCut
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_18.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTrCalc
import Definitions.hex_b7.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTr
import Theorems.hex_52.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvTr_curvTr_core
import Theorems.hex_d9.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dZb_modA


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
theorem _root_.solution : GTCCurvTr := CurvTr.curvTr_core (fun P ρ ζ hζ => dZb_modA P ρ hζ)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
