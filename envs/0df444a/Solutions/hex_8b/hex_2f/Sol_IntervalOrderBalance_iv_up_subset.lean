-- Prove2me | solution 1 for IntervalOrderBalance.iv_up_subset
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:20:23.182807+00:00
-- url     : https://prove2.me/submissions/20819e0f-e74d-41f6-9022-5c70de938e65

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution {a b z : Int × Int} (hr : b.2 ≤ a.2) (haz : ivLt a z) :
    ivLt b z :=
  Int.lt_of_le_of_lt hr haz
