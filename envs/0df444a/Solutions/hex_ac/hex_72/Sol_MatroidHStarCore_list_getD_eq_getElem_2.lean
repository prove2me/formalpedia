-- Prove2me | solution 2 for MatroidHStarCore.list_getD_eq_getElem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:36:57.138732+00:00
-- url     : https://prove2.me/submissions/ba1a76b9-9e64-46e4-bd07-089bdeddaa17

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (l : List Int) (i : Nat) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  unfold List.getD
  rw [List.getElem?_eq_getElem hi]
  rfl
