-- Prove2me | solution 1 for QuantumSchrijver.thm_weierstrass_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:39:59.726316+00:00
-- url     : https://prove2.me/submissions/f908cd3b-1a96-4582-8052-313e7ba8acfa

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (P U p S : Int)
    (hP : S - U ≤ P) (hp : 0 ≤ p) (hpS : p ≤ S) (hU : 0 ≤ U) :
    S * (S - (U + p)) ≤ P * (S - p) := by
  nlinarith [mul_nonneg hU hp, mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hpS)]
