-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_construction_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:35:30.93771+00:00
-- url     : https://prove2.me/submissions/8666f564-fd6d-4868-af68-c3e5ff63abe7

import Definitions.hex_eb.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreDone
import Definitions.hex_a6.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotK
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Theorems.hex_ca.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gCore_of_rotK
import Theorems.hex_fc.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_rotation_K_invariance_holds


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
theorem _root_.solution : GCore := gCore_of_rotK rotation_K_invariance_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
