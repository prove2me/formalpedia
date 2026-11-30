-- Prove2me | solution 1 for Csg.rpsCSG_reachBounded_initial_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:31:00.488581+00:00
-- url     : https://prove2.me/submissions/f4ae25c1-26ed-4e52-965c-944bdb99675a

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Theorems.hex_c9.hex_ab.Thm_P2M_Csg_rpsCSG_reachBounded_initial_succ__f2e1863eab60
import Theorems.hex_df.hex_51.Thm_Csg_rpsCSG_reachBounded_draw_two

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    rpsCSG.reachBounded rpsGoalWin2 3 .initial = 4 / 9 := by
  rw [rpsCSG_reachBounded_initial_succ', rpsCSG_reachBounded_draw_two]
  norm_num
end Csg
