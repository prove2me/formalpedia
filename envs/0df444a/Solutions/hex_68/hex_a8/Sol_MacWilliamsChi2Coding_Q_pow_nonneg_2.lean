-- Prove2me | solution 2 for MacWilliamsChi2Coding.Q.pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:39:52.258915+00:00
-- url     : https://prove2.me/submissions/f777118a-d819-4033-82e8-1d3d3790668f

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {x : Q} (hx : Q.le (Q.ofNat 0) x) (k : Nat) :
    Q.le (Q.ofNat 0) (Q.pow x k) := by
  induction k with
  | zero =>
    simp only [Q.pow, Q.le, Q.ofNat]; omega
  | succ m ih =>
    simp only [Q.pow, Q.le, Q.mul, Q.ofNat] at *
    have h1 : 0 ≤ x.num := by omega
    have h2 : 0 ≤ (Q.pow x m).num := by omega
    have h3 : 0 ≤ x.num * (Q.pow x m).num := Int.mul_nonneg h1 h2
    omega
