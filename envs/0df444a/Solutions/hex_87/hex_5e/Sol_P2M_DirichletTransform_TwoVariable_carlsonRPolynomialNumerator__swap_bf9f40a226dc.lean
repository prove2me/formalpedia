-- Prove2me | solution 1 for P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:17.099378+00:00
-- url     : https://prove2.me/submissions/55774c8f-74c4-4e78-9598-86b0148ba087

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (b₀ b₁ x y : ℂ) :
    carlsonRPolynomialNumerator₂ n b₁ b₀ y x =
      carlsonRPolynomialNumerator₂ n b₀ b₁ x y := by
  unfold carlsonRPolynomialNumerator₂
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [Nat.choose_symm_of_eq_add hs.symm]
  change (Nat.choose n ij.2 : ℂ) *
      (ascPochhammer ℂ ij.2).eval b₁ * (ascPochhammer ℂ ij.1).eval b₀ *
        y ^ ij.2 * x ^ ij.1 = _
  ring
end DirichletTransform.TwoVariable
