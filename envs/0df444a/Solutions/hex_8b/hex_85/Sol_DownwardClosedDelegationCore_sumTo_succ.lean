-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumTo_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:58:34.294217+00:00
-- url     : https://prove2.me/submissions/3e9919fd-9139-4eef-a1cc-83424d68e43b

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (d : Nat) (f : Nat → Int) : sumTo (d + 1) f = sumTo d f + f (d + 1) := rfl
