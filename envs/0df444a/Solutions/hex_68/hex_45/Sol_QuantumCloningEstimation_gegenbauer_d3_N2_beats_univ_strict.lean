-- Prove2me | solution 1 for QuantumCloningEstimation.gegenbauer_d3_N2_beats_univ_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:17:48.596106+00:00
-- url     : https://prove2.me/submissions/4d4f3db1-5899-4f5e-8050-d2d241eedc06

theorem solution :
    (2 * 2 * 30 : Int) > 6 * 6 ∧
    (30 * 30 - 4 * 35 * 3 : Int) = 16 * 30 := by
  omega
