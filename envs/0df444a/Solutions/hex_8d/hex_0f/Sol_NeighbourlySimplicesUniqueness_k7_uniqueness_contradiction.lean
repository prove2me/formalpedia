-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k7_uniqueness_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:36:09.123518+00:00
-- url     : https://prove2.me/submissions/547e10b3-19da-4c82-833e-68630c4ce70b

theorem solution (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 94 * (78 * r - 46 * r2) ≤ 94 * 64 + 156) : False := by
  omega
