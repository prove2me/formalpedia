-- Prove2me | solution 1 for DownwardClosedDelegationCore.ipow_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:58:17.748559+00:00
-- url     : https://prove2.me/submissions/c2dc09b9-f6e3-4e0a-978c-8e4ccff6085a

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (x : Int) (n : Nat) : ipow x (n + 1) = x * ipow x n := rfl
