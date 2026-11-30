-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_twentynine_D31_D37_D45_reduced_absurd_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-15T23:17:14.501749+00:00
-- url     : https://prove2.me/submissions/8598a893-dafd-4ede-aa0f-2f8d261c9309

import Mathlib
import Theorems.hex_f6.hex_fd.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_D31_absurd_v1
import Theorems.hex_78.hex_b5.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_D37_canonical_absurd_v1
import Theorems.hex_09.hex_45.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_D45_q4_cases_absurd

theorem solution (m d D p q4 sigma a b c e : Nat)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) * (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) * (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) * (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hrel : D * sigma = p * m ^ 2) (hDcases : D = 31 ∨ D = 37 ∨ D = 45)
    (hp_eq : p = 2 * D - 1) (hp : p.Prime) (hp4 : p % 4 = 1) (hm0 : m ≠ 0)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x) (hddvd : d ∣ m ^ 2)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 29 ∨ x = q4)
    (hDsupport : ∀ r, r.Prime → r ∣ D → r = 3 ∨ r = 5 ∨ r = 29 ∨ r = q4)
    (hq4prime : q4.Prime) (haEven : Even a) (hbEven : Even b)
    (hcEven : Even c) (heEven : Even e)
    (hD45q4 : D = 45 → q4 = 31 ∨ q4 = 41)
    (ha : 8 ≤ a) (hb : 6 ≤ b) (hc : 4 ≤ c) (he : 2 ≤ e) :
    False := by
  rcases hDcases with h31 | h37 | h45
  · exact OddPerfectNumber.k_one_q2_five_q3_twentynine_D31_absurd_v1
      m a b c e D p q4 sigma hsigma hrel h31 hp_eq hp hDsupport hq4prime
      haEven hbEven hcEven heEven
  · exact OddPerfectNumber.k_one_q2_five_q3_twentynine_D37_canonical_absurd_v1
      m d D p q4 sigma a b c e hsigma hrel h37 hp_eq hp hp4 hm0 hsig hglobal
      hddvd hsupport hDsupport hq4prime haEven hbEven hcEven heEven
  · have hq4cases := hD45q4 h45
    exact OddPerfectNumber.k_one_q2_five_q3_twentynine_D45_q4_cases_absurd
      m a b c e D p q4 sigma hfac hsigma hrel h45 hp_eq hq4cases ha hb hc he
