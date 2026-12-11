-- Prove2me | solution 1 for HeisenbergDavenport.nat_mod_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:41.714305+00:00
-- url     : https://prove2.me/submissions/574833e9-90a6-4ba2-88e2-3878aec7ac7d

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (a p : Nat) (hp : 1 ≤ p) (hle : a ≤ p) (hmod : a % p = 0) :
    a = 0 ∨ a = p := by
  rcases Nat.eq_zero_or_pos a with h | h
  · exact Or.inl h
  · have := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero hmod)
    omega
