-- Prove2me | solution 1 for BiasedGraphLorentzianWall.z2_z3_unique_wall_exceeds_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:01:43.198969+00:00
-- url     : https://prove2.me/submissions/4bc690df-2510-46e4-996a-720f712c67b5

theorem solution (m : Int) (hm : m ≥ 4) :
    2 * m < 3 * (m - 1) ∧ 2 * m < 4 * (m - 1) := by
  omega
