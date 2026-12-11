-- Prove2me | solution 1 for QuantumCRNT.T34_L2_overshoot_prefactor_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:45.164801+00:00
-- url     : https://prove2.me/submissions/aa0a1be9-2d03-4026-99fe-482fd757c1d9

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (k Om g : Int) (hk : 0 ≤ k) (hOm : 0 < Om) (hg : 0 ≤ g) :
    4 * (Om * Om) ≤ 4 * (Om * Om) + 2 * (k * g) + 2 * (k * k) := by
  have h1 : 0 ≤ k * g := mul_nonneg hk hg
  have h2 : 0 ≤ k * k := mul_nonneg hk hk
  linarith
