-- Prove2me | solution 1 for MatroidHStarCore.list_getD_eq_getElem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:35:15.901527+00:00
-- url     : https://prove2.me/submissions/af085231-688d-46ec-8cac-630b05e45171

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (l : List Int) (i : Nat) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]
