-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.disjoint_collar_torus_minimum_Lx_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:44.628708+00:00
-- url     : https://prove2.me/submissions/0b5a910d-601e-4983-b601-bee6bc0c8a23

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx a c b1 b2 : Nat)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hsum : a + b1 + c + b2 ≤ Lx) : 4 ≤ Lx := by
  omega
