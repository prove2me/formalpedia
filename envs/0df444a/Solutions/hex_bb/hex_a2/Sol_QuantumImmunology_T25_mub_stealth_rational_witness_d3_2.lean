-- Prove2me | solution 2 for QuantumImmunology.T25_mub_stealth_rational_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:57:59.302088+00:00
-- url     : https://prove2.me/submissions/15e77432-b128-4f31-af0e-7c4c20289592

theorem solution :
    let alpha := (3 : Int)
    let g := (2 : Int)
    let d := (3 : Int)
    let p3 := (2 : Int) -- p = 2/3
    d * alpha * (p3 * p3) - 3 * d * (alpha - g) * p3 - 9 * g = 0 := by
  decide
