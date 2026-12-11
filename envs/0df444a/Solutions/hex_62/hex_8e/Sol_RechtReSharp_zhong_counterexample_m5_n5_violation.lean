-- Prove2me | solution 1 for RechtReSharp.zhong_counterexample_m5_n5_violation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:46:01.706383+00:00
-- url     : https://prove2.me/submissions/b58a9ce2-8044-461a-b4c4-e5631df266b9

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution :
    zhongScaledC 5 < -(20 ^ 5 : Int) := by decide
