-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_top_of_radial_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:59:24.821688+00:00
-- url     : https://prove2.me/submissions/62280dce-09ae-4bd0-a4cf-42c87ba3438e

import Definitions.hex_28.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfParts
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_d1.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfRadialExhaustion
import Theorems.hex_35.hex_1a.Thm_Formalism_FourierDecayAlt_P_exhaustion_of_radial_form
import Theorems.hex_e5.hex_0c.Thm_Formalism_FourierDecayAlt_P_head_top_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hU5 : PBI.HighestUnipotentIntegral) (hPic : PBI.ExhPic) (hW : PBI.HeadWeightAt) : KB.HeadTop :=
  head_top_of_parts hU5 (exhaustion_of_radial_form hPic) hW
end Formalism.FourierDecayAlt.P
