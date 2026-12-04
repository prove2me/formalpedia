-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.phase_holomorphy_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:43:49.759609+00:00
-- url     : https://prove2.me/submissions/ff4b8ebe-6ead-415f-b71f-8bf2a56a031e

import Definitions.hex_85.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolCut
import Definitions.hex_c2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPh
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_f3.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolConnUniq
import Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
import Definitions.hex_05.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolRest
import Theorems.hex_23.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_Ph_hol_unit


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
theorem _root_.solution : GTCPhHol := by
  intro TT u hu h1 R _ hR
  exact Ph.hol_unit (TT := TT) hu (fun ζ hζ => h1 ζ hζ) hR
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
