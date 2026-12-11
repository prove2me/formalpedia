-- Prove2me | solution 1 for NonPerronKyFan.five_dvd_of_five_dvd_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:35:54.740034+00:00
-- url     : https://prove2.me/submissions/127910be-c130-43f4-9ab4-c1dcbbd3ca36

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (n : Nat) (h : 5 ∣ n * n) : 5 ∣ n := by
  have hm : (n % 5) * (n % 5) % 5 = 0 := by
    rcases h with ⟨k, hk⟩
    have hmod : (n * n) % 5 = 0 := by rw [hk]; omega
    have hmul : (n * n) % 5 = ((n % 5) * (n % 5)) % 5 := Nat.mul_mod n n 5
    omega
  have hr : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hz : n % 5 = 0 := by
    have h0 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h0 with h0 | h0 | h0 | h0 | h0 <;> simp [h0] at hm <;> omega
  exact Nat.dvd_of_mod_eq_zero hz
