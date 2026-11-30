-- Prove2me | solution 1 for Csg.rpsCSG_reachBounded_win1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:26:31.713276+00:00
-- url     : https://prove2.me/submissions/624a8a86-fcd7-40e3-a315-656de6e6e706

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Theorems.hex_c5.hex_f8.Thm_Csg_rpsCSG_stageValue_win1
import Theorems.hex_6d.hex_08.Thm_Csg_CSG_bwInd_zero
import Theorems.hex_e1.hex_4f.Thm_Csg_CSG_reachBounded_succ
import Theorems.hex_58.hex_9f.Thm_Csg_CSG_reachBounded_zero
attribute [local simp] Csg.CSG.bwInd_zero
attribute [local simp] Csg.CSG.reachBounded_zero



set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution (k : ℕ) : rpsCSG.reachBounded rpsGoalWin2 k .win1 = 0 := by
  induction k with
  | zero => simp [CSG.reachBounded_zero, rpsGoalWin2]
  | succ k ih =>
      rw [CSG.reachBounded_succ, if_neg (show ¬ rpsGoalWin2 .win1 by decide),
        rpsCSG_stageValue_win1, ih]
end Csg
