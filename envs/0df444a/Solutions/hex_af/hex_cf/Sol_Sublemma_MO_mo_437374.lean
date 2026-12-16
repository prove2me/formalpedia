-- Prove2me | solution 1 for Sublemma.MO.mo_437374
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:40.652206+00:00
-- url     : https://prove2.me/submissions/7865c51a-e881-4920-8301-4316510f6561

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ a : Fin 7 → ℝ,
    let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let p : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (a 0) * (x * y * z) + MvPolynomial.C (a 1) * (-x ^ 3 + 3 * x * y ^ 2) +
      MvPolynomial.C (a 2) * (3 * x ^ 2 * y - y ^ 3) + MvPolynomial.C (a 3) * (3 * y ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 4) * (-y ^ 3 + 3 * y * z ^ 2) + MvPolynomial.C (a 5) * (3 * x ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 6) * (-x ^ 3 + 3 * x * z ^ 2)
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := by
  intro a
  have hc : ∀ (i : Fin 3) (n : ℕ),
      MvPolynomial.pderiv i ((n : ℕ) : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i n => Derivation.map_natCast _ n
  have h2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i => by simpa using hc i 2
  have h3 : ∀ i : Fin 3, MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i => by simpa using hc i 3
  simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_eq_mul, h3]
  simp [h2, h3]
  ring
