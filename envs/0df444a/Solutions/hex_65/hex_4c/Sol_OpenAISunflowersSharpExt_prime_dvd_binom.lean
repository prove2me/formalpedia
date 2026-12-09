-- Prove2me | solution 1 for OpenAISunflowersSharpExt.prime_dvd_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:09:26.067386+00:00
-- url     : https://prove2.me/submissions/aa6d2634-8542-41aa-b6e2-c791c64febbe

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_14.hex_35.Thm_OpenAISunflowersSharpExt_binom_absorption
import Theorems.hex_86.hex_2d.Thm_OpenAISunflowersSharpExt_prime_coprime_of_lt

open OpenAISunflowersSharpExt

theorem solution (p j : Nat) (hp : IsPrime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ binomNat p j := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have habs := binom_absorption p' j'
  have hdvd_prod : (p' + 1) ∣ (j' + 1) * binomNat (p' + 1) (j' + 1) :=
    ⟨binomNat p' j', habs⟩
  have hcop : Nat.Coprime (p' + 1) (j' + 1) := prime_coprime_of_lt (p' + 1) (j' + 1) hp hj1 hjp
  exact hcop.dvd_of_dvd_mul_left hdvd_prod
