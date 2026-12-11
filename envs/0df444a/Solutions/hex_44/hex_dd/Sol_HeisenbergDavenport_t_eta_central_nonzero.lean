-- Prove2me | solution 1 for HeisenbergDavenport.t_eta_central_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:43.017189+00:00
-- url     : https://prove2.me/submissions/1a341a15-ac3b-48ee-bf38-c82db96df780

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (p a1 a2 b1 b2 c1 c2 d : Nat)
    (hp : 3 ≤ p)
    (ha1 : a1 ≤ p - 1) (ha2 : a2 ≤ p - 1)
    (hb1 : b1 ≤ p - 1) (hb2 : b2 ≤ p - 1)
    (hc1 : c1 ≤ p - 1) (hc2 : c2 ≤ p - 1)
    (hd : d ≤ p - 1)
    (hlen_pos : 1 ≤ a1 + a2 + b1 + b2 + c1 + c2 + d)
    (hlen_le : a1 + a2 + b1 + b2 + c1 + c2 + d ≤ p)
    (hx0 : (a1 + a2 + c1 + c2) % p = 0)
    (hy0 : (b1 + b2 + c1 + c2) % p = 0) :
    (a2 + b2 + c2 + d) % p ≠ 0 := by
  have key : ∀ a, a ≤ p → a % p = 0 → a = 0 ∨ a = p := by
    intro a hle hm
    rcases Nat.eq_zero_or_pos a with h | h
    · exact Or.inl h
    · have := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero hm)
      omega
  intro hz
  rcases key _ (by omega) hx0 with h1 | h1 <;> rcases key _ (by omega) hy0 with h2 | h2 <;>
    rcases key _ (by omega) hz with h3 | h3 <;> omega
