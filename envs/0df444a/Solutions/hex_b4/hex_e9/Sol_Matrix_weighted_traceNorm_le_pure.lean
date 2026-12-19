-- Prove2me | solution 1 for Matrix.weighted_traceNorm_le_pure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:31.849994+00:00
-- url     : https://prove2.me/submissions/ed31c59c-e4e9-4640-ada1-7561ded8c900

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Theorems.hex_61.hex_f4.Thm_Matrix_exists_unitary_polar

noncomputable section

section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

namespace Matrix

variable {X Q I : Type*} [Fintype X] [Fintype Q] [Fintype I]

end Matrix

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

end HermitianMat

/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem unitary_conjTranspose_mul_self (U : Matrix.unitaryGroup n ℂ) :
    U.valᴴ * U.val = 1 := U.property.1

private theorem unitary_mul_conjTranspose_self (U : Matrix.unitaryGroup n ℂ) :
    U.val * U.valᴴ = 1 := U.property.2

/-- Elementary Hilbert-Schmidt Cauchy-Schwarz for complex matrices:
`Re Tr(Aᴴ * B) ≤ √(Re Tr(Aᴴ * A)) * √(Re Tr(Bᴴ * B))`. -/
private theorem re_trace_conjTranspose_mul_le (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace.re ≤ Real.sqrt (Aᴴ * A).trace.re * Real.sqrt (Bᴴ * B).trace.re := by
  have hAA : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hBB : (Bᴴ * B).trace.re = ∑ i, ∑ j, ‖B j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hAB : (Aᴴ * B).trace.re ≤ ∑ p : n × n, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    calc
      (star (A j i) * B j i).re ≤ ‖star (A j i) * B j i‖ := Complex.re_le_norm _
      _ = ‖A j i‖ * ‖B j i‖ := by rw [norm_mul, norm_star]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
  calc
    (Aᴴ * B).trace.re ≤ ∑ p : n × n, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := hAB
    _ ≤ Real.sqrt (∑ p : n × n, ‖A p.2 p.1‖ ^ 2) * Real.sqrt (∑ p : n × n, ‖B p.2 p.1‖ ^ 2) := hcs
    _ = Real.sqrt (Aᴴ * A).trace.re * Real.sqrt (Bᴴ * B).trace.re := by
      rw [hAA, hBB, Fintype.sum_prod_type, Fintype.sum_prod_type]
end Matrix
end

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution (R : Matrix n n ℂ) (hR : R.PosSemidef)
    (X : HermitianMat n ℂ) :
    (R * X.mat * R).traceNorm ≤ Real.sqrt (R ^ 4).trace.re * ‖X‖ := by
  obtain ⟨W, hW⟩ := exists_unitary_polar (R * X.mat * R)
  have hRstar : Rᴴ = R := hR.isHermitian.eq
  have h1 : (R * X.mat * R).traceNorm = ((R * W.val * R)ᴴ * X.mat).trace.re := by
    unfold traceNorm
    have heq : W.valᴴ * (R * X.mat * R) = CFC.sqrt ((R * X.mat * R)ᴴ * (R * X.mat * R)) := by
      nth_rw 1 [hW]
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self W, Matrix.one_mul]
    rw [← heq]
    have htr : (W.valᴴ * (R * X.mat * R)).trace = ((R * W.val * R)ᴴ * X.mat).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRstar]
      calc
        (W.valᴴ * (R * X.mat * R)).trace = ((W.valᴴ * R * X.mat) * R).trace := by
          congr 1; simp only [Matrix.mul_assoc]
        _ = (R * (W.valᴴ * R * X.mat)).trace := Matrix.trace_mul_comm _ _
        _ = (R * (W.valᴴ * R) * X.mat).trace := by simp only [Matrix.mul_assoc]
    rw [htr]
  rw [h1]
  have hcs1 := re_trace_conjTranspose_mul_le (R * W.val * R) X.mat
  have hXnorm : Real.sqrt (X.matᴴ * X.mat).trace.re = ‖X‖ := by
    rw [X.H.eq, HermitianMat.norm_eq_sqrt_inner_self]
  rw [hXnorm] at hcs1
  have hR2 : ((R * W.val * R)ᴴ * (R * W.val * R)).trace.re ≤ (R ^ 4).trace.re := by
    have htr2 : ((R * W.val * R)ᴴ * (R * W.val * R)).trace =
        ((W.val * (R * R))ᴴ * ((R * R) * W.val)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hRstar]
      calc
        (R * (W.valᴴ * R) * (R * W.val * R)).trace =
            ((R * W.valᴴ * R * R * W.val) * R).trace := by
          congr 1; simp only [Matrix.mul_assoc]
        _ = (R * (R * W.valᴴ * R * R * W.val)).trace := Matrix.trace_mul_comm _ _
        _ = (R * R * W.valᴴ * (R * R * W.val)).trace := by simp only [Matrix.mul_assoc]
    rw [htr2]
    have hcs2 := re_trace_conjTranspose_mul_le (W.val * (R * R)) ((R * R) * W.val)
    have hL : ((W.val * (R * R))ᴴ * (W.val * (R * R))).trace = (R ^ 4).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRstar]
      calc
        (R * R * W.valᴴ * (W.val * (R * R))).trace =
            (R * R * (W.valᴴ * W.val) * (R * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (R ^ 4).trace := by
          rw [unitary_conjTranspose_mul_self W, Matrix.mul_one]
          congr 1; simp [pow_succ, Matrix.mul_assoc]
    have hR' : (((R * R) * W.val)ᴴ * ((R * R) * W.val)).trace = (R ^ 4).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRstar]
      calc
        (W.valᴴ * (R * R) * (R * R * W.val)).trace =
            ((W.valᴴ * R * R * R * R) * W.val).trace := by
          congr 1; simp only [Matrix.mul_assoc]
        _ = (W.val * (W.valᴴ * R * R * R * R)).trace := Matrix.trace_mul_comm _ _
        _ = ((W.val * W.valᴴ) * (R * R * (R * R))).trace := by simp only [Matrix.mul_assoc]
        _ = (R ^ 4).trace := by
          rw [unitary_mul_conjTranspose_self W, Matrix.one_mul]
          congr 1; simp [pow_succ, Matrix.mul_assoc]
    rw [hL, hR'] at hcs2
    have hR4_nn : 0 ≤ (R ^ 4).trace.re := by
      have hp : (R ^ 4).PosSemidef := by
        have : R ^ 4 = (R * R)ᴴ * (R * R) := by
          rw [Matrix.conjTranspose_mul, hRstar]; simp [pow_succ, Matrix.mul_assoc]
        rw [this]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      exact (Complex.nonneg_iff.mp hp.trace_nonneg).1
    simpa [Real.mul_self_sqrt hR4_nn] using hcs2
  exact hcs1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR2) (norm_nonneg X))
