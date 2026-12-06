-- Prove2me | solution 1 for ssc_d1_mode_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.354547+00:00
-- url     : https://prove2.me/submissions/ce62d45e-4763-4af2-9038-66cbcdbe2a8f

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset


theorem solution {R σ : Type} [CommSemiring R] (p : ℕ) (modulus : (2:R)^p = 0)
    (P : MvPolynomial σ R) (weight : σ → ℕ) (x : σ → R) :
    MvPolynomial.eval (fun z => (2:R)^(weight z)*x z) P =
      (P.support.filter (fun d => d.sum (fun z k => weight z*k) < p)).sum
        (fun d => P.coeff d * d.prod (fun z k => ((2:R)^(weight z)*x z)^k)) := by
  classical
  rw [MvPolynomial.eval_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d.sum (fun z k => weight z*k) < p
  · simp [h, Finsupp.prod]
  · have weightEq : d.support.prod (fun z => ((2:R)^(weight z))^(d z)) =
        (2:R)^(d.sum (fun z k => weight z*k)) := by
      simp only [← pow_mul, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have vanish : (2:R)^(d.sum (fun z k => weight z*k)) = 0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [hj, pow_add, modulus, zero_mul]
    simp only [h, if_false]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, weightEq, vanish, zero_mul, mul_zero]
