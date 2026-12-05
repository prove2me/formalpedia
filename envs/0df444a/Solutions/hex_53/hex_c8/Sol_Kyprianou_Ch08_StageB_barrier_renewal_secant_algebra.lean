-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.barrier_renewal_secant_algebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:54:08.533829+00:00
-- url     : https://prove2.me/submissions/72ab0723-6417-4d04-bfac-bd3c97ee3e78

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (F G W : ℝ → ℝ) (r a b : ℝ)
    (hb : W b ≠ 0) (hd : W b - W a ≠ 0)
    (ha : F a = G a + W a / W b * (F a - G b))
    (hr : F r = G r + W r / W b * (F a - G b)) :
    F r = G r - W r * ((G b - G a) / (W b - W a)) := by
  have hcycle : (W b - W a) * (F a - G b) = W b * (G a - G b) := by
    field_simp [hb] at ha
    linear_combination ha
  have hc : F a - G b = W b * (G a - G b) / (W b - W a) :=
    (eq_div_iff hd).mpr (by simpa only [mul_comm] using hcycle)
  rw [hr, hc]
  field_simp [hb, hd]
  ring
