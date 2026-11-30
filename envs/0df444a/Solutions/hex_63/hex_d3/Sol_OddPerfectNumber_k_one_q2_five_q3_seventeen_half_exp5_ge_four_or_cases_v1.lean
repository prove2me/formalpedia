-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_seventeen_half_exp5_ge_four_or_cases_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-18T16:07:52.863449+00:00
-- url     : https://prove2.me/submissions/1401232d-c663-4244-a072-60a7621b576e

import Mathlib
import Theorems.hex_55.hex_17.Thm_OddPerfectNumber_k_one_q2_five_q3_seventeen_half_exp5_one_forces_q4_31_v1
import Theorems.hex_e7.hex_21.Thm_OddPerfectNumber_k_one_q2_five_q3_seventeen_half_exp5_ne_two_v1
import Theorems.hex_2d.hex_3d.Thm_OddPerfectNumber_k_one_q2_five_q3_seventeen_b_three_forces_q4_19531_v1

-- EXPONENT CONVENTION: a,b,c,e are HALF exponents; full exponents are twice these.
-- Pure-logic combiner over three Proved children; no new number theory.
-- HELD: submit only after one_forces_q4_31_v1 is remotely Proved.
theorem solution (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 17 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 17 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 17 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 17 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h17mem : 17 ∈ (m ^ 2).primeFactors)
    (h17exp : (m ^ 2).factorization 17 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    4 ≤ b ∨ q4 = 31 ∨ q4 = 19531 := by
  have h1 := OddPerfectNumber.k_one_q2_five_q3_seventeen_half_exp5_one_forces_q4_31_v1
    p m d q4 a b c e sigma hp hp4 hm hpm hprod hsig hsupport hq4prime hq4gt
    hfac hsigma hglobal h3mem h3exp h5mem h5exp h17mem h17exp ha hb hc he
  have h2 := OddPerfectNumber.k_one_q2_five_q3_seventeen_half_exp5_ne_two_v1
    p m d q4 a b c e sigma hp hp4 hm hpm hprod hsig hsupport hq4prime hq4gt
    hfac hsigma hglobal h3mem h3exp h5mem h5exp h17mem h17exp ha hb hc he
  have h3 := OddPerfectNumber.k_one_q2_five_q3_seventeen_b_three_forces_q4_19531_v1
    p m d q4 a b c e sigma hp hp4 hm hpm hprod hsig hsupport hq4prime hq4gt
    hfac hsigma hglobal h3mem h3exp h5mem h5exp h17mem h17exp ha hb hc he
  by_cases hb1 : b = 1
  · rcases h1 with hne | h31
    · exact False.elim (hne hb1)
    · exact Or.inr (Or.inl h31)
  · by_cases hb3 : b = 3
    · rcases h3 with hne3 | h19
      · exact False.elim (hne3 hb3)
      · exact Or.inr (Or.inr h19)
    · have h4 : 4 ≤ b := by omega
      exact Or.inl h4
