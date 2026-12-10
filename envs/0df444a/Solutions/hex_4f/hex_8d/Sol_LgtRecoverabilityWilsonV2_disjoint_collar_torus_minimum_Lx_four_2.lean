-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.disjoint_collar_torus_minimum_Lx_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:59:48.163048+00:00
-- url     : https://prove2.me/submissions/2522c6d3-af89-4013-b01f-77f5c768f356

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx a c b1 b2 : Nat)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hsum : a + b1 + c + b2 ≤ Lx) : 4 ≤ Lx := by
  omega
