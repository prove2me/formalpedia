-- Prove2me | solution 2 for QuantumEcology.T36_planar_configuration_zero_volume
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:21:48.083752+00:00
-- url     : https://prove2.me/submissions/137e16fd-84a6-4a06-a619-29857f77a09e

theorem solution (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    -- Last column is all zeros => cofactor expansion along column 4 gives 0 identically!
    (0 : Int) * x1 + 0 * y1 + 0 * x2 + 0 * y2 + 0 * x3 + 0 * y3 + 0 * x4 + 0 * y4 = 0 := by
  omega
