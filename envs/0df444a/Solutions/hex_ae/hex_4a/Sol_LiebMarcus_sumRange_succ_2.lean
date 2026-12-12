-- Prove2me | solution 2 for LiebMarcus.sumRange_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:39:12.996765+00:00
-- url     : https://prove2.me/submissions/cc967935-abd9-446d-ad6a-2893d297e556

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := rfl
