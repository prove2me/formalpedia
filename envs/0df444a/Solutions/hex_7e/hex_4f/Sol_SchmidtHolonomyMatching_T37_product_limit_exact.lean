-- Prove2me | solution 1 for SchmidtHolonomyMatching.T37_product_limit_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:40:09.346331+00:00
-- url     : https://prove2.me/submissions/4755523b-52da-4147-aa6a-d61985453209

import Mathlib.Tactic

theorem solution (q : Int) (hq : 0 < q) :
    q / (2 * q - q) = 1 := by
  have : 2 * q - q = q := by ring
  rw [this]; exact Int.ediv_self hq.ne'
