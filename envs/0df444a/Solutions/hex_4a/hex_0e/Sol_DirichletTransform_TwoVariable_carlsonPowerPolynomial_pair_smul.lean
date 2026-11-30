-- Prove2me | solution 1 for DirichletTransform.TwoVariable.carlsonPowerPolynomial_pair_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:26:13.569049+00:00
-- url     : https://prove2.me/submissions/4b2460c4-57fc-48d1-b2bc-1f124a935089

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Theorems.hex_57.hex_4e.Thm_DirichletTransform_carlsonPowerPolynomial_smul


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (a x y : ℂ) :
    carlsonPowerPolynomial n (pair (a * x) (a * y)) =
      MvPolynomial.C (a ^ n) * carlsonPowerPolynomial n (pair x y) := by
  have h : pair (a * x) (a * y) = fun i ↦ a * pair x y i := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact carlsonPowerPolynomial_smul n a (pair x y)
end DirichletTransform.TwoVariable
