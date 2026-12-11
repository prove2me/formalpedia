-- Prove2me | solution 1 for QuantumSynapticPlasticity.T32_zeno_purification_gain_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:07:48.611695+00:00
-- url     : https://prove2.me/submissions/c011dcb3-33b3-432b-84a6-fcce16a65cee

import Mathlib.Tactic

theorem solution (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    0 < 4 * (w * w) - a * a := by
  nlinarith [mul_pos (sub_pos.2 hpt) (show (0:Int) < 2*w+a by linarith)]
