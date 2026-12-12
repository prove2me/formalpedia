-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.sq_div9_le_sq_div8_sub1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:53:44.975334+00:00
-- url     : https://prove2.me/submissions/1a20b04b-fe81-47f3-b9d8-6dc8824522c0

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (S : Nat) (hS : 7 ≤ S) :
    (S * S) / 9 ≤ (S * S) / 8 - 1 := by
  cases Nat.decLt S 9 with
  | isTrue hlt =>
    have h78 : S = 7 ∨ S = 8 := by omega
    cases h78 with
    | inl h7 => subst h7; decide
    | inr h8 => subst h8; decide
  | isFalse hge =>
    have h9 : 9 ≤ S := by omega
    have hsq : 81 ≤ S * S := Nat.mul_le_mul h9 h9
    omega
