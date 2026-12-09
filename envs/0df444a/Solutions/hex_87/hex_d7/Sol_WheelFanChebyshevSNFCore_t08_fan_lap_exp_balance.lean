-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t08_fan_lap_exp_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:29:51.077905+00:00
-- url     : https://prove2.me/submissions/754964d0-388e-4f27-9906-a329cbb123b3

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 1) :
    (n - 1) + 1 + 1 = n + 1 := by omega
