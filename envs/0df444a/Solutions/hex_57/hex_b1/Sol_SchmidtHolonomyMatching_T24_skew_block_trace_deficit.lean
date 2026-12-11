-- Prove2me | solution 1 for SchmidtHolonomyMatching.T24_skew_block_trace_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:37:55.127557+00:00
-- url     : https://prove2.me/submissions/9c5e18a2-d34e-48a3-b3c0-5b5167e8447e

theorem solution (k : Int) (hk : 1 ≤ k) :
    1 - 2 * k < 2 * k + 1 := by
  omega
