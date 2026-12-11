-- Prove2me | solution 1 for FunctionalBatchCodes.T20_hyperplane_avoiding_remaining_budget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:52.008086+00:00
-- url     : https://prove2.me/submissions/fd4cb3d8-b442-4fc0-9da8-3dbb236dfe3f

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (h : Nat) (hh : 4 ≤ h) :
    2 * h + 1 ≥ h + h / 2 + 2 := by omega
