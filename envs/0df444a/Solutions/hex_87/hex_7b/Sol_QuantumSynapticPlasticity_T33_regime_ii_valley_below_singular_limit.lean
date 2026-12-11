-- Prove2me | solution 1 for QuantumSynapticPlasticity.T33_regime_ii_valley_below_singular_limit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:08:09.522278+00:00
-- url     : https://prove2.me/submissions/2c4c1662-6b6b-4d1d-a972-173a67f5bb5a

import Mathlib.Tactic

theorem solution (u2 a2 : Int) (hlt : u2 < 2 * a2) :
    0 < (2 * a2 - u2) * (2 * a2 - u2) := by
  have : 0 < 2 * a2 - u2 := by linarith
  positivity
