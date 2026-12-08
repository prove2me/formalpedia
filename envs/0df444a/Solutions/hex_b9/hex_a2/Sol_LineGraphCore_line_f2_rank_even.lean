-- Prove2me | solution 1 for LineGraphCore.line_f2_rank_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:39:19.045485+00:00
-- url     : https://prove2.me/submissions/dd990da2-031f-4000-bd07-31d50073e61f

theorem solution (k : Nat) (hk : 1 ≤ k) :
    2 * ((2 * k - 1) / 2) = 2 * k - 2 := by
  omega
