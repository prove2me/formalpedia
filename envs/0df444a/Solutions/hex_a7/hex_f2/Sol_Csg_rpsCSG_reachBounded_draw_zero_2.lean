-- Prove2me | solution 2 for Csg.rpsCSG_reachBounded_draw_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:38.125289+00:00
-- url     : https://prove2.me/submissions/2b88eb34-e4d5-47b2-8947-f2083330e1ec

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
set_option autoImplicit true
open Csg
theorem solution : rpsCSG.reachBounded rpsGoalWin2 0 .draw = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
