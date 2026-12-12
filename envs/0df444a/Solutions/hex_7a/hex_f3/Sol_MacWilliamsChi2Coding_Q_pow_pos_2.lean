-- Prove2me | solution 2 for MacWilliamsChi2Coding.Q.pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:40:09.118458+00:00
-- url     : https://prove2.me/submissions/4b075621-0608-401b-8c71-4ff4e388c985

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {x : Q} (hx : Q.lt (Q.ofNat 0) x) (k : Nat) :
    Q.lt (Q.ofNat 0) (Q.pow x k) := by
  induction k with
  | zero =>
    simp only [Q.pow, Q.lt, Q.ofNat]; omega
  | succ m ih =>
    simp only [Q.pow, Q.lt, Q.mul, Q.ofNat] at *
    have h1 : 0 < x.num := by omega
    have h2 : 0 < (Q.pow x m).num := by omega
    have h3 : 0 < x.num * (Q.pow x m).num := Int.mul_pos h1 h2
    omega
