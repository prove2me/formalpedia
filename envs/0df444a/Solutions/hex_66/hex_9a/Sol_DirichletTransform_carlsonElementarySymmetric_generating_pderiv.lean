-- Prove2me | solution 1 for DirichletTransform.carlsonElementarySymmetric_generating_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:55.628588+00:00
-- url     : https://prove2.me/submissions/b4583c96-4fa1-4973-9955-ba4a5ef19bae

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Theorems.hex_d8.hex_b8.Thm_DirichletTransform_carlsonElementarySymmetric_generating_polynomial

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (w : ℂ) (z : ι → ℂ) (i : ι) :
    w * (∏ j ∈ Finset.univ.erase i, (1 + w * z j)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1),
        w ^ n * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z := by
  have hz (s : Finset ι) (hi : i ∉ s) :
      MvPolynomial.pderiv i (∏ j ∈ s, (1 + MvPolynomial.C w * MvPolynomial.X j)) = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      simp [hj, Derivation.leibniz, ih hi.2, hi.1, smul_eq_mul]
  have H := congrArg (MvPolynomial.pderiv i)
    (carlsonElementarySymmetric_generating_polynomial (ι := ι) w)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Derivation.leibniz] at H
  simp only [hz _ (Finset.notMem_erase _ _), smul_zero, zero_add] at H
  have H' := congrArg (MvPolynomial.eval z) H
  simpa [Derivation.leibniz, smul_eq_mul, mul_comm] using H'
end DirichletTransform
