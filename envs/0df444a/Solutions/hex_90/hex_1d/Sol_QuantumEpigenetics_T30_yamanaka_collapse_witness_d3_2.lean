-- Prove2me | solution 2 for QuantumEpigenetics.T30_yamanaka_collapse_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:06:22.973901+00:00
-- url     : https://prove2.me/submissions/5bde3bb5-2772-4078-8c1e-d031e6a18db9

theorem solution :
    let d := (3 : Int)
    let kappa := (4 : Int)
    let delta24 := (34 : Int)
    let g24 := (3 : Int)
    (4 * (d - 1) * delta24 < d * kappa * 24) ∧
    (d * kappa * 24 < 4 * (d - 1) * (delta24 + g24)) := by
  decide
