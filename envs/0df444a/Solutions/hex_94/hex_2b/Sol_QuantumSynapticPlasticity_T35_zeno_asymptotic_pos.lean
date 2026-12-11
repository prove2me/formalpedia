-- Prove2me | solution 1 for QuantumSynapticPlasticity.T35_zeno_asymptotic_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:07:26.917233+00:00
-- url     : https://prove2.me/submissions/bb758686-f2c2-45e4-902f-433e32386a82

import Mathlib.Tactic

theorem solution (a gp w : Int) (ha : 0 < a) (hgp : 0 < gp) (hw : w ≠ 0) :
    0 < w * w ∧ 0 < 2 * a * gp := by
  exact ⟨mul_self_pos.2 hw, by positivity⟩
