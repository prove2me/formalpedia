-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.infidelity_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:25:08.164669+00:00
-- url     : https://prove2.me/submissions/cbc60a99-b190-43a2-b109-4a0c9b5df406

import Mathlib
import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (F S : Int) (h0 : 0 ≤ F) (hFS : F ≤ S) :
    0 ≤ S * S - F * F ∧ S * S - F * F ≤ 2 * S * (S - F) := by
  constructor <;> nlinarith
