-- Prove2me | solution 2 for AbelianRamsey.complementary_F_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:27:45.404934+00:00
-- url     : https://prove2.me/submissions/814f5709-386c-45a5-9109-9b9453675bd1

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (p d t : Nat) (hp : HasModInv p)
    (hd1 : 1 ≤ d) (hdp : d < p) (ht1 : 1 ≤ t) (htp : t < p) :
    (t + (t * d) % p) + ((p - t) + ((p - t) * d) % p) = 2 * p := by
  rcases hp with ⟨hp5, _, hinv⟩
  have htd_ne : (t * d) % p ≠ 0 := by
    intro h0
    rcases hinv d hd1 hdp with ⟨b, _, _, hdb⟩
    have h1 : ((t * d) * b) % p = 0 := by
      rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    have h2 : (t * (d * b)) % p = t := by
      rw [Nat.mul_mod, hdb, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt htp]
    rw [Nat.mul_assoc] at h1
    omega
  have hsum : (t * d) % p + ((p - t) * d) % p = p := by
    have hadd : t * d + (p - t) * d = p * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmod0 : ((t * d) % p + ((p - t) * d) % p) % p = 0 := by
      rw [← Nat.add_mod, hadd, Nat.mul_mod_right]
    have hlt1 : (t * d) % p < p := Nat.mod_lt _ (by omega)
    have hlt2 : ((p - t) * d) % p < p := Nat.mod_lt _ (by omega)
    by_cases ha : (t * d) % p + ((p - t) * d) % p < p
    · rw [Nat.mod_eq_of_lt ha] at hmod0; omega
    · by_cases heq : (t * d) % p + ((p - t) * d) % p = p
      · exact heq
      · exfalso
        have : ((t * d) % p + ((p - t) * d) % p) % p = (t * d) % p + ((p - t) * d) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  omega
