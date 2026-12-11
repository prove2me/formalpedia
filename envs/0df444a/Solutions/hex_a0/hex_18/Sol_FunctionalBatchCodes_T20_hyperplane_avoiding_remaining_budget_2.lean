-- Prove2me | solution 2 for FunctionalBatchCodes.T20_hyperplane_avoiding_remaining_budget
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:19:36.992265+00:00
-- url     : https://prove2.me/submissions/b7ba1698-a1ec-4b85-84a0-10ab8370ec6c

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (h : Nat) (hh : 4 ≤ h) :
    2 * h + 1 ≥ h + h / 2 + 2 := by
  omega
