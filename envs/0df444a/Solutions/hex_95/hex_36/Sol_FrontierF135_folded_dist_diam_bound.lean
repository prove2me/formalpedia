-- Prove2me | solution 1 for FrontierF135.folded_dist_diam_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:31:25.247031+00:00
-- url     : https://prove2.me/submissions/3b9f390b-c95b-4aa5-a9b3-d7c0dc50381f

theorem solution (w d : Nat) :
    min w (d - w) ≤ d / 2 := by omega
