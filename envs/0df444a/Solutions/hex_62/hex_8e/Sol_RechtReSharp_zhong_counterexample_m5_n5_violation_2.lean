-- Prove2me | solution 2 for RechtReSharp.zhong_counterexample_m5_n5_violation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:46:02.250857+00:00
-- url     : https://prove2.me/submissions/587e865f-ffc4-4612-9a7d-e1a716c8fd7e

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution :
    zhongScaledC 5 < -(20 ^ 5 : Int) := by
  decide
