-- Prove2me | solution 3 for Csg.rpsCSG_reachBounded_initial_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:51.020958+00:00
-- url     : https://prove2.me/submissions/d1bf5d65-26d6-4422-8b16-80ed631d3944

import Mathlib
import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
set_option autoImplicit true
open Csg
theorem solution : rpsCSG.reachBounded rpsGoalWin2 0 .initial = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rpsCSG.reachBounded; try unfold rpsGoalWin2; try unfold initial; first | rfl | simp_all | ring | omega | grind | aesop)
