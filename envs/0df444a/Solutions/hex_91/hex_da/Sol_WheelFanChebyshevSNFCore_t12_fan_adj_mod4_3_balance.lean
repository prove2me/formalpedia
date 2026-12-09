-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t12_fan_adj_mod4_3_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:30:48.174379+00:00
-- url     : https://prove2.me/submissions/b6228758-166b-49b7-82f1-b7ca6b5e7262

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 1) :
    (n - 1) + 1 + 1 = n + 1 := by omega
