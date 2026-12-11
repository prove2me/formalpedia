-- Prove2me | solution 2 for HeisenbergDavenport.nat_mod_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:09:55.689745+00:00
-- url     : https://prove2.me/submissions/c247bafe-9f6d-4e4c-9d63-8f85ee3bff0f

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (a p : Nat) (hp : 1 ≤ p) (hle : a ≤ p) (hmod : a % p = 0) :
    a = 0 ∨ a = p := by
  rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
  by_cases hq2 : 2 ≤ q
  · have hm : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
    omega
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · left; omega
    · right; omega
