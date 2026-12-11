-- Prove2me | solution 1 for Width3Beyond3Tenths.thm27_s7_Bmax_always_d_over_1mq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:27:05.211248+00:00
-- url     : https://prove2.me/submissions/b8d227bb-8c42-480a-bf78-f43502c3854a

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (S d q : Int) (hS : 0 < S) (_hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    2 * S < 3 * (S - q) := by omega
