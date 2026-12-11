-- Prove2me | solution 1 for QuantumCloningEstimation.univ_cloning_beats_estimation_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:12:56.52973+00:00
-- url     : https://prove2.me/submissions/ec2ef0f9-f499-47ca-a572-91d0a62eebb2

theorem solution (d M : Int) (hd : 2 ≤ d) :
    (d + 2 * M - 1) - 2 * M = d - 1 ∧ 0 < d - 1 := by
  omega
