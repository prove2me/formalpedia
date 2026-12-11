-- Prove2me | solution 1 for QuantumCoherenceGeometry.smio_rho_perp_asymptotic_boost_all_dm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:31.695392+00:00
-- url     : https://prove2.me/submissions/1028ca4a-0198-4795-8c4f-7761fdfe15eb

import Mathlib.Tactic
theorem solution (d m : Int)
    (hd : 3 ≤ d) (hm : 2 ≤ m) :
    m < d * (m - 1) ∧
    d * (m - 1) - m = (d - 2) * (m - 1) + (m - 2) := by
  constructor <;> nlinarith
