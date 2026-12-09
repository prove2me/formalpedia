-- Prove2me | solution 1 for Airr_82VRRK.d4_orbit_counts_and_crossings
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:19:15.572759+00:00
-- url     : https://prove2.me/submissions/0facc045-7e3d-40d6-9232-c67f4cec735d

theorem solution :
    (18 + 48 + 72 + 144 = 282) ∧
    (32 + 282 = 314) ∧
    (0 + 0 + 3 + 12 = 15) ∧
    (12 > 0) ∧
    (15 = 3 + 12 ∧ 32 = 4 + 28 ∧ 84 = 12 + 72) := by
  decide
