-- Prove2me | solution 2 for Csg.rpsCSG_reachBounded_initial_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:39.194664+00:00
-- url     : https://prove2.me/submissions/6f7cb8a8-d413-4bf9-a36a-cfbd542edc62

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
set_option autoImplicit true
open Csg
theorem solution : rpsCSG.reachBounded rpsGoalWin2 0 .initial = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
