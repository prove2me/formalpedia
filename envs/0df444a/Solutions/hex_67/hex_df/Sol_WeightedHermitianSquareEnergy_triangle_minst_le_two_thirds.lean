-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.triangle_minst_le_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:54:32.39479+00:00
-- url     : https://prove2.me/submissions/f1381d4a-4d00-4dd7-9381-6f0addf23b0d

theorem solution (x1 x2 x3 : Int) (h1 : x1 <= x3) (h2 : x2 <= x3) :
    3 * (x1 + x2) <= 2 * (x1 + x2 + x3) := by
  omega
