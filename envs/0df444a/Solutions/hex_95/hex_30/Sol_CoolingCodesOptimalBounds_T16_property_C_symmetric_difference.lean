-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T16_property_C_symmetric_difference
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:47:27.803356+00:00
-- url     : https://prove2.me/submissions/1490fe00-453f-40eb-9c37-b4d76f62235f

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w inter : Nat) (hw : 2 ≤ w) (hi : inter ≤ 1) :
    2 * (w - 2) + 1 ≤ 2 * w - 2 * inter := by
  omega
