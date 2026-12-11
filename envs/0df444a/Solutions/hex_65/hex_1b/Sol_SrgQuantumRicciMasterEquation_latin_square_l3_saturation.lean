-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.latin_square_l3_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:56:16.268456+00:00
-- url     : https://prove2.me/submissions/eff9feb9-a1dc-420a-898e-50be1832202e

import Mathlib
theorem solution (n : Int) (hn : n ≥ 4) :
    let k := 3 * (n - 1)
    let lam := n
    let mu := 6
    -- Cleared by 4*mu = 24:
    let f24 (x : Int) := 4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
    f24 (n - 3) = 6 * (3 * n + 6) ∧
    (n * n * n + 4) < (3 * n + 6) * n * n := by
  intro k lam mu f24
  constructor
  · simp only [f24, k, lam, mu]; ring
  · have h : (0:Int) < n * n := by positivity
    nlinarith [mul_pos h (by omega : (0:Int) < n)]
