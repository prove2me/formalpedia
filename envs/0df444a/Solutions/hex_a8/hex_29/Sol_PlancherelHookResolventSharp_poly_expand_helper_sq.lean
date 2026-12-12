-- Prove2me | solution 1 for PlancherelHookResolventSharp.poly_expand_helper_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:12:45.015382+00:00
-- url     : https://prove2.me/submissions/47999932-4c7a-449a-b4a3-4ff8fbc486a8

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]
