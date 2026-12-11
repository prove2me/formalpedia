-- Prove2me | solution 1 for RechtReSharp.k2_pass_m4_n7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:45:33.571949+00:00
-- url     : https://prove2.me/submissions/f703b50f-423c-41f4-bc67-0d668bb9d15b

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution :
    4 * (7 - 1) * 2 <= (7 : Int) * 7 * (2 - 1) := by omega
