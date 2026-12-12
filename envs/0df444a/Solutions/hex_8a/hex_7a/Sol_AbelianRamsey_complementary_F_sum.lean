-- Prove2me | solution 1 for AbelianRamsey.complementary_F_sum
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:23:49.667974+00:00
-- url     : https://prove2.me/submissions/71b5ddd6-d5ea-4fb3-9fb9-243039d880a2

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (p d t : Nat) (hp : HasModInv p)
    (hd1 : 1 ≤ d) (hdp : d < p) (ht1 : 1 ≤ t) (htp : t < p) :
    (t + (t * d) % p) + ((p - t) + ((p - t) * d) % p) = 2 * p := by
  obtain ⟨b, _, _, hb⟩ := hp.2.2 d hd1 hdp
  have hn : (t * d) % p ≠ 0 := by
    intro h
    have back : ((t * d) % p * b) % p = t := by
      rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, hb,
        Nat.mul_one, Nat.mod_eq_of_lt htp]
    rw [h, Nat.zero_mul, Nat.zero_mod] at back
    omega
  have ht : t + (p - t) = p := by omega
  have hs : (t * d) % p + ((p - t) * d) % p = p := by
    have add := @Nat.mod_add_mod_eq (t * d) ((p - t) * d) p
    rw [← Nat.add_mul, ht, show p * d % p = 0 by simp] at add
    split at add <;> omega
  omega
