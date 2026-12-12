-- Prove2me | solution 1 for LiebMarcus.sumRange_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:36:44.880519+00:00
-- url     : https://prove2.me/submissions/1e18b9f4-1ecd-49c5-af47-a2776a02406a

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := by
  rfl
