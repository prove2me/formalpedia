-- Prove2me | solution 1 for OddPerfectNumber.no_dris_five_s_ge_two_not_even_nonsq_odd_val_prime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @frederico.cancado
-- created : 2026-12-18T16:29:11.355504+00:00
-- url     : https://prove2.me/submissions/45cbcf4f-d419-43fe-aac2-5fd6ea181fef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5b.hex_a7.Thm_OddPerfectNumber_six_block_prime_sieve
import Theorems.hex_4a.hex_19.Thm_OddPerfectNumber_no_dris_five_sieved_five_divides
import Theorems.hex_e7.hex_43.Thm_OddPerfectNumber_no_dris_five_sieved_five_free

theorem solution (p m s : Nat) (hp : p.Prime)
    (hp2 : p != 2) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hs2 : 2 ≤ s)
    (hs_not_even : ¬ Even s) (hs_nsq : ¬ ∃ r, s = r ^ 2)
    (hl : ∃ ℓ : Nat, ℓ.Prime ∧ ℓ ≠ 3 ∧ ℓ ∣ p ^ 4 + p ^ 2 + 1 ∧ Odd (padicValNat ℓ s)) :
    ¬ (2 * m ^ 2 = (∑ d ∈ (p ^ 5).divisors, d) * s ∧
      (∑ d ∈ (m ^ 2).divisors, d) = p ^ 5 * s) := by
  rintro ⟨h₁, h₂⟩
  have hc := hp.coprime_iff_not_dvd.mpr hpm
  have pos : 0 < p ^ 5 * m ^ 2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos (show 0 < m by obtain ⟨b, hb⟩ := hm; omega) _)
  have hn : Nat.Perfect (p ^ 5 * m ^ 2) := by
    apply (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mpr
    rw [(hc.pow 5 2).sum_divisors_mul, h₂]
    calc
      _ = p ^ 5 * ((∑ d ∈ (p ^ 5).divisors, d) * s) := by ac_rfl
      _ = 2 * (p ^ 5 * m ^ 2) := by rw [← h₁]; ac_rfl
  obtain ⟨h3, hp5, h7, cases5⟩ := OddPerfectNumber.six_block_prime_sieve p m 0 hp hp4 hpm hn
  rcases cases5 with ⟨h5, hr7, hn7, hn11, hcases⟩ | ⟨hn5, hr5, h711⟩
  · exact OddPerfectNumber.no_dris_five_sieved_five_divides p m s hp hp2 hp4 hm hpm hs2
      hs_not_even hs_nsq hl h3 hp5 h5 hr7 hn7 hn11 hcases ⟨h₁, h₂⟩
  · exact OddPerfectNumber.no_dris_five_sieved_five_free p m s hp hp2 hp4 hm hpm hs2
      hs_not_even hs_nsq hl h3 hp5 hn5 hr5 h7 h711 ⟨h₁, h₂⟩
