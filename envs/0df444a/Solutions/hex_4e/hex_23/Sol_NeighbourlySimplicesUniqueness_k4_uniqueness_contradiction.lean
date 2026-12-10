-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k4_uniqueness_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:35:29.744048+00:00
-- url     : https://prove2.me/submissions/c3ffc2bf-0506-4519-aee3-47ad4713a269

theorem solution (r : Nat) (hr : r ≥ 1)
    (hbal : 10 * (12 + 24 * r) ≤ 10 * 24 + 48) : False := by
  omega
