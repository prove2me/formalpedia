-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_nineteen_exp5_two_forces_q4_31
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-13T22:50:06.742661+00:00
-- url     : https://prove2.me/submissions/4f873188-2808-42ff-9755-582f362f3555

import Mathlib
import Theorems.hex_45.hex_1e.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp5_two_role
import Theorems.hex_1f.hex_0d.Thm_OddPerfectNumber_k_one_p31_hprod_odd_square_absurd

theorem solution (p m d q4 : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors,
      x = 3 ∨ x = 5 ∨ x = 19 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 19 < q4)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2) :
    q4 = 31 := by
  have hrole := OddPerfectNumber.k_one_q2_five_q3_nineteen_exp5_two_role
    p m d q4 hp hm hpm hprod hsig hsupport hq4prime hq4gt h5mem h5exp
  rcases hrole with hp31 | hq431
  · exact False.elim (OddPerfectNumber.k_one_p31_hprod_odd_square_absurd
      p m d hm hprod hp31)
  · exact hq431
