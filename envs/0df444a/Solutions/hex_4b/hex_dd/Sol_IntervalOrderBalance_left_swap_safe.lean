-- Prove2me | solution 1 for IntervalOrderBalance.left_swap_safe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:20:40.045496+00:00
-- url     : https://prove2.me/submissions/fa693aa5-7c2c-4623-853c-d97695dd95d0

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_43.hex_72.Thm_IntervalOrderBalance_iv_down_subset

open IntervalOrderBalance

theorem solution {x y z : Int × Int} (hl : x.1 ≤ y.1) (hny : ¬ ivLt z y) :
    ¬ ivLt z x :=
  fun hzx => hny (iv_down_subset hl hzx)
