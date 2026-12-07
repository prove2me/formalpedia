-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.degree_of_lift_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:18.493255+00:00
-- url     : https://prove2.me/submissions/9a5c1f32-abdc-451a-93c0-4a5782025ae2

import Definitions.hex_4c.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightAverageSmoothComm
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_95.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegLift
import Theorems.hex_1f.hex_90.Thm_Formalism_FourierDecayAlt_P_PBG_degLift_of_parts
import Theorems.hex_c4.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBG_right_average_smooth_comm
import Theorems.hex_67.hex_77.Thm_Formalism_FourierDecayAlt_P_left_fubini_normalized_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.DegLift :=
  Formalism.FourierDecayAlt.P.PBG.degLift_of_parts Formalism.FourierDecayAlt.P.left_fubini_normalized_tower Formalism.FourierDecayAlt.P.PBG.right_average_smooth_comm
end Formalism.FourierDecayAlt.P
