-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.room_off_grid_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:44:17.444215+00:00
-- url     : https://prove2.me/submissions/e90874c3-1bc1-4ce0-9c67-b284985a0869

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
theorem solution : Formalism.FourierDecayAlt.P.PBD.RoomOffGridS := by
  first
  | exact Formalism.FourierDecayAlt.P.PBD.roomOffGridS
  | (intros; exact Formalism.FourierDecayAlt.P.PBD.roomOffGridS)
  | (apply Formalism.FourierDecayAlt.P.PBD.roomOffGridS <;> first | assumption | infer_instance)
