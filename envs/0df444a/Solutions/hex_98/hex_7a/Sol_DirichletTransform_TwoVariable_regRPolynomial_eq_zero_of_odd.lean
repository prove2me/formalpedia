-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRPolynomial_eq_zero_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:29:55.629483+00:00
-- url     : https://prove2.me/submissions/595399ca-1bfa-450d-bfe3-09004e20c1d1

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Theorems.hex_d3.hex_a5.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__eq_zero_of_odd_464def41737f
public import Theorems.hex_b4.hex_0e.Thm_P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (hn : Odd n) (b x : ℂ) :
    regRPolynomial n b b x (-x) = 0 := by
  rw [regRPolynomial_eq_numerator₂_mul_one_div_Gamma,
    carlsonRPolynomialNumerator₂_eq_zero_of_odd n hn b x, zero_mul]
end DirichletTransform.TwoVariable
