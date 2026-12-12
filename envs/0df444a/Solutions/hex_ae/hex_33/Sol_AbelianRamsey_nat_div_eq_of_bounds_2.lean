-- Prove2me | solution 2 for AbelianRamsey.nat_div_eq_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:28:30.26151+00:00
-- url     : https://prove2.me/submissions/ce32d81f-8aad-4952-bab3-d30eb27e850e

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (x d q : Nat) (hd : 0 < d)
    (hlo : q * d ≤ x) (hhi : x < (q + 1) * d) : x / d = q := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [Nat.add_mul, Nat.one_mul] at hhi
  by_cases hlt : x / d < q
  · exfalso
    have h3 : (x / d + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d] at h3
    omega
  · by_cases hgt : q < x / d
    · exfalso
      have h3 : (q + 1) * d ≤ (x / d) * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d] at h3
      omega
    · omega
