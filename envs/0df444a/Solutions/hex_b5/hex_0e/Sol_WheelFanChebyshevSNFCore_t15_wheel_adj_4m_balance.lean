-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t15_wheel_adj_4m_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:31:38.868329+00:00
-- url     : https://prove2.me/submissions/4cf37843-5c91-483c-956b-886f2f61630a

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 2 = n + 1 := by omega
