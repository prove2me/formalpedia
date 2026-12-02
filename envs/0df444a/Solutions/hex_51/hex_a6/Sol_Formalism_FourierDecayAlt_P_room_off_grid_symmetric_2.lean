-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.room_off_grid_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:27.814127+00:00
-- url     : https://prove2.me/submissions/bc4f04b4-c9b2-4fbf-b533-325e49c72ca6

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_23.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RoomOffGridSymmetric
import Theorems.hex_5e.hex_03.Thm_Formalism_FourierDecayAlt_P_PBD_roomOffGridS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBD.RoomOffGridS := Formalism.FourierDecayAlt.P.PBD.roomOffGridS
end Formalism.FourierDecayAlt.P
