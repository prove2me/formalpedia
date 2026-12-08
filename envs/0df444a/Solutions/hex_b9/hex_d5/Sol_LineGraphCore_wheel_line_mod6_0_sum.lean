-- Prove2me | solution 1 for LineGraphCore.wheel_line_mod6_0_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:52:47.693489+00:00
-- url     : https://prove2.me/submissions/eaa8b873-1715-4c8c-b6f3-f242ac9415ec

theorem solution (r : Nat) (hr : 1 ≤ r) :
    (6 * r) + (6 * r - 3) + 1 + 2 = 2 * (6 * r) := by
  omega
