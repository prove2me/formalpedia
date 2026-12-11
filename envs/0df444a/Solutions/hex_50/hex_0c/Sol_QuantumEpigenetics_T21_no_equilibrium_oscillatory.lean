-- Prove2me | solution 1 for QuantumEpigenetics.T21_no_equilibrium_oscillatory
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:02:12.732454+00:00
-- url     : https://prove2.me/submissions/e18254e1-c16e-4862-9648-4a1630b9b23b

import Mathlib.Tactic

theorem solution (s g w : Int) (hosc : g * g < 4 * (w * w)) : 0 < 4 * (s * s - g * s + w * w) := by nlinarith [sq_nonneg (2 * s - g)]
