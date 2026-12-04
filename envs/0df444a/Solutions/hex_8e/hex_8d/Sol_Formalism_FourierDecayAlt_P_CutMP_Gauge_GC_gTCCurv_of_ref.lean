-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTCCurv_of_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:58:21.416315+00:00
-- url     : https://prove2.me/submissions/832e56d1-1786-4d46-9c97-0f1f46b39063

import Definitions.hex_85.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolCut
import Definitions.hex_c2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPh
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_f3.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolConnUniq
import Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
import Definitions.hex_05.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolRest
import Theorems.hex_28.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_phase_curvature_holds
import Theorems.hex_9f.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_connection_phase_holds
import Theorems.hex_88.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_connection_uniqueness_holds
import Theorems.hex_ce.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCCurv_of_cut
import Theorems.hex_62.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_phase_relation_holds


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
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (hRef : GTCRef) : GTCCurv :=
  gTCCurv_of_cut hRef phase_relation_holds connection_uniqueness_holds connection_phase_holds phase_curvature_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
