-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.thmPActualCpt_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:47:20.585601+00:00
-- url     : https://prove2.me/submissions/37f542b9-9fa0-474c-a320-9b23d5ecf9ec

import Definitions.hex_ad.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETop
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
import Definitions.hex_b9.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWaveOutJ
import Definitions.hex_0e.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSESiteOpsC
import Definitions.hex_d5.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfStepSquare
import Definitions.hex_43.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopHer
import Theorems.hex_1c.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutSE_stepExp0_of_leaves
import Theorems.hex_b6.hex_d3.Thm_Formalism_FourierDecayAlt_P5_HerD_thmPActualCpt_of_stepExp0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hO : OneLetterDens) (hS : DensSmoothCls) (hR : RadDecay) :
    Formalism.FourierDecayAlt.P5.ThmPActualCpt :=
  Formalism.FourierDecayAlt.P5.HerD.thmPActualCpt_of_stepExp0 (stepExp0_of_leaves hO hS hR)
end Formalism.FourierDecayAlt.P.CutSE
