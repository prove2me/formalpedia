-- Prove2me | solution 2 for Csg.rpsSteps_draw_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:43.414033+00:00
-- url     : https://prove2.me/submissions/940fe8d7-724c-4676-bf91-219d114ab768

import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Definitions.hex_24.hex_ae.Def_Csg_RewardUntilCertificate
import Definitions.hex_03.hex_13.Def_Csg_RockPaperScissorsSteps
set_option autoImplicit true
open Csg
theorem solution : rpsSteps RPSState.draw = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
