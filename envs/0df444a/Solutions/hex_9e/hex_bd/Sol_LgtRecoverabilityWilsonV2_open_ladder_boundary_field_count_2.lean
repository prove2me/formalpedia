-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.open_ladder_boundary_field_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:57:51.795465+00:00
-- url     : https://prove2.me/submissions/c333b823-5b7b-418b-96d6-dd976bb253c9

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx : Nat) (hLx : 2 ≤ Lx) :
    3 + 3 + 2 * (Lx - 2) = 2 * Lx + 2 := by
  omega
