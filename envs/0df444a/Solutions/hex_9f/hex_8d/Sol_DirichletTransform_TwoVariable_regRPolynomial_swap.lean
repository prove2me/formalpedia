-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRPolynomial_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:20.486863+00:00
-- url     : https://prove2.me/submissions/06d9893c-65a8-4e7f-bdac-0fb61d65d345

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Theorems.hex_87.hex_5e.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
public import Theorems.hex_b4.hex_0e.Thm_P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (b₀ b₁ x y : ℂ) :
    regRPolynomial n b₁ b₀ y x = regRPolynomial n b₀ b₁ x y := by
  rw [regRPolynomial_eq_numerator₂_mul_one_div_Gamma,
    regRPolynomial_eq_numerator₂_mul_one_div_Gamma,
    carlsonRPolynomialNumerator₂_swap]
  congr 2
  ring_nf
end DirichletTransform.TwoVariable
