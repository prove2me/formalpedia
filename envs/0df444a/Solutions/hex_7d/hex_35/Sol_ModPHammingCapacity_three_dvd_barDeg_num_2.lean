-- Prove2me | solution 2 for ModPHammingCapacity.three_dvd_barDeg_num
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:56:27.407007+00:00
-- url     : https://prove2.me/submissions/014b8e6a-f486-4ea5-8a20-4307ca95cbda

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_c0.hex_cc.Thm_ModPHammingCapacity_zwPow_one_plus_mod6

open ModPHammingCapacity

theorem solution (n : Nat) :
    3 ∣ (2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n)) := by
  have h2mod : ((2 ^ n : Nat) : Int) % 3 = ((2 ^ (n % 2) : Nat) : Int) % 3 := by
    have h2 : ∀ q r, (2 ^ (2 * q + r)) % 3 = (2 ^ r) % 3 := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
          have hstep : 2 * (q + 1) + r = (2 * q + r) + 2 := by omega
          rw [hstep, Nat.pow_add, Nat.mul_mod, ih]
          have : 2 ^ 2 % 3 = 1 := rfl
          rw [this, Nat.mul_one, Nat.mod_mod]
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hnat : 2 ^ n % 3 = 2 ^ (n % 2) % 3 := by
      calc 2 ^ n % 3 = 2 ^ (2 * (n / 2) + n % 2) % 3 := by rw [← hdiv]
        _ = 2 ^ (n % 2) % 3 := h2 (n / 2) (n % 2)
    exact_mod_cast hnat
  have hmod : (2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n)) % 3 = 0 := by
    rw [zwPow_one_plus_mod6]
    have hsub := Int.sub_emod (2 * ((2 ^ n : Nat) : Int)) (zwTrace (zwPow (1, 1) (n % 6))) 3
    rw [Int.mul_emod, h2mod] at hsub
    rw [hsub]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h
    · have h2r : n % 2 = 0 := by omega
      rw [h, h2r]; decide
    · have h2r : n % 2 = 1 := by omega
      rw [h, h2r]; decide
    · have h2r : n % 2 = 0 := by omega
      rw [h, h2r]; decide
    · have h2r : n % 2 = 1 := by omega
      rw [h, h2r]; decide
    · have h2r : n % 2 = 0 := by omega
      rw [h, h2r]; decide
    · have h2r : n % 2 = 1 := by omega
      rw [h, h2r]; decide
  exact Int.dvd_of_emod_eq_zero hmod
