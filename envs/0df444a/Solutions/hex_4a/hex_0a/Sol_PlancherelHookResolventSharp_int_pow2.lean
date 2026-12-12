-- Prove2me | solution 1 for PlancherelHookResolventSharp.int_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:10:02.566546+00:00
-- url     : https://prove2.me/submissions/43580a7c-a256-459b-b17b-0e2c3915b05e

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x : Int) : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
