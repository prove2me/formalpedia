-- Prove2me | solution 1 for PlancherelHookResolventSharp.int_pow4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:10:30.833425+00:00
-- url     : https://prove2.me/submissions/bc8f73f6-232b-4ebe-b92f-5956827b6353

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x : Int) : x ^ 4 = x * x * x * x := by simp [Int.pow_succ, Int.pow_zero]
