-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.conditional_three_quarters_dual_lp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:36:58.959385+00:00
-- url     : https://prove2.me/submissions/0df1634f-d9f5-4ec6-ad38-08abcb70a099

theorem solution
    (r r2 n Delta : Int)
    (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hmaster : 24 * n + 180 * r - 108 * r2 ≤ 72 * Delta) :
    n < 3 * Delta := by
  omega
