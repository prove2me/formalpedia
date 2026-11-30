-- Prove2me | solution 1 for PvsNP.binary_coefficients_of_frobenius_eval_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:11:28.542065+00:00
-- url     : https://prove2.me/submissions/6374b1aa-c28f-4236-b3ee-0cb465e533d6

import Mathlib

set_option autoImplicit false

open Polynomial

theorem solution {F : Type*}
    [Field F] [Fintype F] [CharP F 2] (p : F[X])
    (small : p.natDegree < Fintype.card F)
    (agree : ∀ x : F, (p.map (frobenius F 2)).eval x = p.eval x) :
    ∀ i, p.coeff i = 0 ∨ p.coeff i = 1 := by
  have fixed : p.map (frobenius F 2) = p :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ p Function.injective_id agree
      (max_lt ((Polynomial.natDegree_map_le).trans_lt small) small)
  intro i
  have square : p.coeff i ^ 2 = p.coeff i := by
    simpa only [Polynomial.coeff_map, frobenius_def] using
      congrArg (fun q : F[X] => q.coeff i) fixed
  have factor : p.coeff i * (p.coeff i - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, square, sub_self]
  exact (mul_eq_zero.mp factor).imp id sub_eq_zero.mp

#print axioms solution
