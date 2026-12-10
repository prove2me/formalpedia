-- Prove2me | solution 1 for QuantumImmunology.T25_mub_stealth_rational_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:38:32.339528+00:00
-- url     : https://prove2.me/submissions/891cb522-4855-4d05-a12a-3f62db76126b

import Mathlib.Tactic.NormNum
theorem solution :
    let alpha := (3 : Int)
    let g := (2 : Int)
    let d := (3 : Int)
    let p3 := (2 : Int)
    d * alpha * (p3 * p3) - 3 * d * (alpha - g) * p3 - 9 * g = 0 := by
  intro alpha g d p3
  simp only [alpha, g, d, p3]
  norm_num
