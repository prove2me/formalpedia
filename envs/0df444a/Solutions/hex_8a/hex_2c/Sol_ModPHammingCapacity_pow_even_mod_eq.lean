-- Prove2me | solution 1 for ModPHammingCapacity.pow_even_mod_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:18:19.00108+00:00
-- url     : https://prove2.me/submissions/e176e9f6-873f-4375-8c7c-434a055fe8a6

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (p a b : Nat) (hsq : (a * a) % p = (b * b) % p) :
    ∀ k : Nat, (a ^ (2 * k)) % p = (b ^ (2 * k)) % p
  | 0 => rfl
  | k + 1 => by
      have ih := solution p a b hsq k
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2, Nat.pow_add, Nat.pow_add, Nat.pow_two, Nat.pow_two,
          Nat.mul_mod, Nat.mul_mod (b ^ (2 * k)), ih, hsq]
