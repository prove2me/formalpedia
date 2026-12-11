-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.paley_curvature_vs_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:55:03.581476+00:00
-- url     : https://prove2.me/submissions/818b2c64-1f20-4225-ac67-d756d1ff2396

import Mathlib

set_option autoImplicit false

theorem solution (t : Int) (ht : t ≥ 2) :
    let q := 4 * t + 1
    let k := 2 * t
    (t - 1) * q + 4 < k * q ∧
    (t - 1) * q < (t - 1) * q + 4 := by
  intro q k
  simp only [q, k]
  constructor <;> nlinarith
