-- Prove2me | solution 1 for BkmEntropicCurvature.thm17_gp0_ness_purity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:21:16.484104+00:00
-- url     : https://prove2.me/submissions/8ffe4ea8-3de2-456e-87ff-cf8da024fc95

theorem solution (h Om : Int) :
    (h * h + 2 * Om * Om) * (h * h + 2 * Om * Om) - h * h * (h * h + 4 * Om * Om)
    = (2 * Om * Om) * (2 * Om * Om) := by
  grind
