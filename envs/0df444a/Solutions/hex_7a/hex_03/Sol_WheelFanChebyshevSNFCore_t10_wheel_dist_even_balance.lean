-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t10_wheel_dist_even_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:30:19.595787+00:00
-- url     : https://prove2.me/submissions/6d7562c0-c0b9-41d5-9fe4-cdef0918e96d

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 2 + 1 = n + 1 := by omega
