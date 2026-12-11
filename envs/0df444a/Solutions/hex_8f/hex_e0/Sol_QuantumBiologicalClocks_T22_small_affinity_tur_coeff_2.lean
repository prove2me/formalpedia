-- Prove2me | solution 2 for QuantumBiologicalClocks.T22_small_affinity_tur_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:17:48.417595+00:00
-- url     : https://prove2.me/submissions/8b185f4c-9055-4f6c-a6c0-329fc6751e4c

theorem solution (p q : Int) :
    4 * (q + p) - 3 * (3 * q + p) = -(5 * q - p) := by
  omega
