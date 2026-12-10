-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.open_ladder_boundary_field_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:56:44.667208+00:00
-- url     : https://prove2.me/submissions/e9888c15-ea01-4b36-bfaa-9dfd7097ca75

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution (Lx : Nat) (hLx : 2 ≤ Lx) :
    3 + 3 + 2 * (Lx - 2) = 2 * Lx + 2 := by omega
