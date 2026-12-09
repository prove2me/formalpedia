-- Prove2me | solution 1 for CartanSymmetricSpaceSync.circulant_floor_d4_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:41:59.2934+00:00
-- url     : https://prove2.me/submissions/1148d1bb-2b67-43a4-99f3-4db73ab82db7

theorem solution (d : Int) (hd : 5 ≤ d) :
    3 * d ≤ 7 * (2 * (d / 4) + 1) := by
  omega
