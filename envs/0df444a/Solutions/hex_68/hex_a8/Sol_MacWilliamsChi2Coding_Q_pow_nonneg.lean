-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:39:00.72616+00:00
-- url     : https://prove2.me/submissions/62012f0f-a8af-4b2b-9a7d-a4f337888bf6

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {x : Q} (hx : Q.le (Q.ofNat 0) x) (k : Nat) :
    Q.le (Q.ofNat 0) (Q.pow x k) := by
  simp [Q.le, Q.ofNat] at hx ⊢
  induction k with
  | zero => simp [Q.pow, Q.ofNat]
  | succ k ih =>
    rw [Q.pow]
    exact Int.mul_nonneg hx ih
