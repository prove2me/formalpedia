-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_nineteen_exponent_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-14T09:23:39.671344+00:00
-- url     : https://prove2.me/submissions/73ed6181-cc25-436b-83f3-08f5c8a736f2

import Mathlib
import Theorems.hex_3d.hex_13.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp3_ge_eight
import Theorems.hex_92.hex_0a.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp19_ge_four
import Theorems.hex_5d.hex_e4.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp5_ge_six_unconditional

theorem solution (p m d q4 sigma a b c e D : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 19 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 19 < q4)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = a)
    (h3pos : 0 < a) (h3even : Even a)
    (h19mem : 19 ∈ (m ^ 2).primeFactors)
    (h19exp : (m ^ 2).factorization 19 = c)
    (h19pos : 0 < c) (h19even : Even c)
    (hsigma_p : sigma = (∑ i ∈ Finset.range (a + 1), 3 ^ i) * (∑ i ∈ Finset.range (b + 1), 5 ^ i) * (∑ i ∈ Finset.range (c + 1), 19 ^ i) * (∑ i ∈ Finset.range (e + 1), 547 ^ i))
    (hsigma_eq_p : sigma = 1093 * d)
    (hpow : 5 ^ 6 ∣ m ^ 2)
    (h3 : ¬ 5 ∣ ∑ i ∈ Finset.range (a + 1), 3 ^ i)
    (h19 : ¬ 5 ∣ ∑ i ∈ Finset.range (c + 1), 19 ^ i)
    (h547 : ¬ 5 ∣ ∑ i ∈ Finset.range (e + 1), 547 ^ i)
    (hfac_q : m ^ 2 = 3 ^ 6 * 5 ^ b * 19 ^ c * 1093 ^ e)
    (hsigma_q : sigma = (∑ i ∈ Finset.range (6 + 1), 3 ^ i) * (∑ i ∈ Finset.range (b + 1), 5 ^ i) * (∑ i ∈ Finset.range (c + 1), 19 ^ i) * (∑ i ∈ Finset.range (e + 1), 1093 ^ i))
    (hrel_q : D * sigma = p * m ^ 2)
    (hDcases_q : D = 3 ∨ D = 9 ∨ D = 15 ∨ D = 19 ∨ D = 27 ∨ D = 45)
    (hp_q : p = 2 * D - 1)
    (hb : 6 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e)
    (hsigma_eq : sigma = p * d)
    (hD : (p + 1) / 2 < 185)
    (hsigma : sigma = (∑ i ∈ Finset.range (a + 1), 3 ^ i) * (∑ i ∈ Finset.range (b + 1), 5 ^ i) * (∑ i ∈ Finset.range (c + 1), 19 ^ i) * (∑ i ∈ Finset.range (e + 1), q4 ^ i))
    (hq4 : ¬ 5 ∣ ∑ i ∈ Finset.range (e + 1), q4 ^ i)
    (hsupport_eq : (m ^ 2).primeFactors = {3, 5, 19, q4})
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5pos : 0 < (m ^ 2).factorization 5)
    (h5even : Even ((m ^ 2).factorization 5))
    (h5exp : (m ^ 2).factorization 5 = b)
    (hupper : sigma ≤ 2 * m ^ 2)
    (hsigma_canonical : sigma = (∑ i ∈ Finset.range ((m ^ 2).factorization 3 + 1), 3 ^ i) * (∑ i ∈ Finset.range ((m ^ 2).factorization 5 + 1), 5 ^ i) * (∑ i ∈ Finset.range ((m ^ 2).factorization 19 + 1), 19 ^ i) * (∑ i ∈ Finset.range ((m ^ 2).factorization q4 + 1), q4 ^ i)) :
    8 ≤ a ∧ 6 ≤ b ∧ 4 ≤ c := by
  have ha8 := OddPerfectNumber.k_one_q2_five_q3_nineteen_exp3_ge_eight
      p m d q4 sigma a b c e D hp hp4 hm hpm hprod hsig hsupport hq4prime hq4gt
      h3mem h3exp h3pos h3even hsigma_p hsigma_eq_p hpow h3 h19 h547 hfac_q hsigma_q
      hrel_q hDcases_q hp_q hb hc he
  have hc4 := OddPerfectNumber.k_one_q2_five_q3_nineteen_exp19_ge_four
      p m d q4 sigma a b c e hp hm hpm hprod hsig hsigma_eq hsupport hq4prime hq4gt
      h19mem h19exp h19pos h19even hD hpow hsigma h3 h19 hq4
  have hb6_fact := OddPerfectNumber.k_one_q2_five_q3_nineteen_exp5_ge_six_unconditional
      p m d q4 sigma hp hp4 hm hpm hprod hsig hsupport_eq hsupport hq4prime hq4gt
      h5mem h5pos h5even hupper hsigma_canonical
  have hb6 : 6 <= b := by
    have h := hb6_fact
    rw [h5exp] at h
    exact h
  exact ⟨ha8, hb6, hc4⟩


