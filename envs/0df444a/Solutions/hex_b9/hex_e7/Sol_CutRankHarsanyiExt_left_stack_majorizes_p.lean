-- Prove2me | solution 1 for CutRankHarsanyiExt.left_stack_majorizes_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:59:39.666292+00:00
-- url     : https://prove2.me/submissions/826dfad3-678c-424b-8f2d-8ede0257333e

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_1c.hex_68.Thm_CutRankHarsanyiExt_dom_tail_sum_le

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (r : Nat) (p q : List Int) (hdom : Dom p q) :
    takeSum (r + 1) p ≤ (sumInt p - sumInt q) + takeSum (r + 1) q := by
  have htail := dom_tail_sum_le (r + 1) p q hdom
  omega
