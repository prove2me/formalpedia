-- Prove2me | solution 1 for QuantumChemotaxis.T26_saturation_scaling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:04:20.158479+00:00
-- url     : https://prove2.me/submissions/891c215b-b5e8-48be-b8b2-0e67547a3862

theorem solution (A d w : Int) :
    A * (A * A + d * d) * w + 2 * A * (A * A + d * d) + 2 * (A * A - d * d) =
    A * (A * A + d * d) * w + (2 * (A * (A * A)) + 2 * (A * (d * d)) + 2 * (A * A) - 2 * (d * d)) := by
  have h1 : 2 * A * (A * A + d * d) = 2 * (A * (A * A)) + 2 * (A * (d * d)) := by
    rw [Int.mul_add, Int.mul_assoc 2 A (A * A), Int.mul_assoc 2 A (d * d)]
  rw [h1]
  omega
