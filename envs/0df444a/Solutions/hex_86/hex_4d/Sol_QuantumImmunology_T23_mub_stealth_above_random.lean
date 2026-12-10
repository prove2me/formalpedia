-- Prove2me | solution 1 for QuantumImmunology.T23_mub_stealth_above_random
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:36:03.65161+00:00
-- url     : https://prove2.me/submissions/8077962a-2374-4d3e-938d-d477e70f56cb

import Mathlib.Tactic

theorem solution (alpha g d : Int)
    (ha : 0 < alpha) (hd : 2 ≤ d) :
    let Qd := alpha - d * (alpha - g) - d * g
    Qd = -(alpha * (d - 1)) ∧ Qd < 0 := by
  intro Qd
  constructor
  · simp only [Qd]; ring
  · simp only [Qd]; nlinarith
