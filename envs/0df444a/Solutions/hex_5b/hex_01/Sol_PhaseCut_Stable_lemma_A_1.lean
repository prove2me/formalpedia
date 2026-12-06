-- Prove2me | solution 1 for PhaseCut.Stable.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:06:05.8128+00:00
-- url     : https://prove2.me/submissions/e2fc42fc-23f4-40aa-a3d0-39088f83e68d

import Mathlib
import Definitions.hex_c3.hex_a8.Def_PhaseCut_Stable_Defs
import Theorems.hex_97.hex_89.Thm_PhaseCut_Stable_eq_21
import Theorems.hex_af.hex_02.Thm_PhaseCut_Stable_eq_22
namespace PhaseCut.Stable

open Matrix
open scoped ComplexOrder


open scoped Matrix MatrixOrder ComplexOrder
private lemma projHerm21 {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) : (projRange A)ᴴ = projRange A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp only [projRange,LinearEquiv.apply_symm_apply]
  exact (LinearMap.range A.toEuclideanLin).starProjection_isSymmetric.adjoint_eq
private lemma projSquare21 {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) : projRange A * projRange A = projRange A := by
  apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,projRange,LinearEquiv.apply_symm_apply]
  exact congrArg (fun T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) => T.toLinearMap) (LinearMap.range A.toEuclideanLin).isIdempotentElem_starProjection
open scoped Matrix.Norms.Frobenius
private lemma frobNorm21 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : frob X = ‖X‖ := by
  rw [frob,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]; norm_num

/-- **Lemma A.1** (p. 24). Let `C > 0` and `D = 2C + 2√2 + 1`. If `V_PC` minimizes (13) for
`b = |Ax₀| + b_{n,PC}`, `‖b_{n,PC}‖₂ ≤ ‖Ax₀‖₂` and `‖V_PC − (Ax₀)(Ax₀)*‖₂ > D ‖Ax₀‖₂ ‖b_{n,PC}‖₂`, then
`‖V^∥_PC − (Ax₀)(Ax₀)*‖₂ > 2C ‖Ax₀‖₂ ‖b_{n,PC}‖₂`. -/
theorem _root_.solution {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) (x₀ : Fin p → ℂ) (C : ℝ) (hC : 0 < C)
    (bnPC : Fin n → ℝ) (VPC : Matrix (Fin n) (Fin n) ℂ)
    (hV : IsMin13 A (absAx A x₀ + bnPC) VPC)
    (hsmall : vnorm bnPC ≤ cnorm (A *ᵥ x₀))
    (hbad : (2 * C + 2 * Real.sqrt 2 + 1) * cnorm (A *ᵥ x₀) * vnorm bnPC
      < frob (VPC - outer A x₀)) :
    2 * C * cnorm (A *ᵥ x₀) * vnorm bnPC < frob (Vpar A VPC - outer A x₀) := by
  classical
  let X := cnorm (A *ᵥ x₀)
  let B := vnorm bnPC
  have xn : 0 ≤ X := Real.sqrt_nonneg _
  have bn : 0 ≤ B := Real.sqrt_nonneg _
  have sm : B ≤ X := hsmall
  let P := projRange A
  let Q := 1-P
  have ph : Pᴴ=P := projHerm21 A
  have pp : P*P=P := projSquare21 A
  have qq : Q*Q=Q := by dsimp only [Q]; rw [sub_mul,mul_sub P,pp]; simp
  have qh : Qᴴ=Q := by simp [Q,ph]
  have trn : 0 ≤ (Vperp A VPC).trace.re := by simpa only [Vperp,←show Q=1-projRange A from rfl,qh] using (Complex.nonneg_iff.mp (hV.1.mul_mul_conjTranspose_same Q).trace_nonneg).1
  have te : (Vpar A VPC).trace.re ≤ VPC.trace.re := by
    change (P*VPC*P).trace.re ≤ _; change 0 ≤ (Q*VPC*Q).trace.re at trn
    rw [Matrix.trace_mul_cycle,qq,Matrix.trace_mul_comm Q,show VPC*Q=VPC-VPC*P by simp [Q,mul_sub],Matrix.trace_sub,Complex.sub_re] at trn
    rw [Matrix.trace_mul_cycle,pp,Matrix.trace_mul_comm P]; linarith
  have vv (b : Fin n → ℝ) : vnorm b = ‖WithLp.toLp 2 b‖ := by simp [vnorm,EuclideanSpace.norm_eq,Real.norm_eq_abs]
  have va : vnorm (absAx A x₀) = X := by simp [X,vnorm,cnorm,absAx]
  have sumBd : vnorm (absAx A x₀ + bnPC) ≤ 2*X := calc
    _ ≤ vnorm (absAx A x₀)+vnorm bnPC := by simpa [vv,WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 (absAx A x₀)) (WithLp.toLp 2 bnPC)
    _ ≤ 2*X := by rw [va]; change X+B≤_; linarith
  have tr : VPC.trace.re = vnorm (absAx A x₀ + bnPC)^2 := by
    rw [vnorm,Real.sq_sqrt (by positivity),Matrix.trace,Complex.re_sum]; apply Finset.sum_congr rfl; intro i _; simpa only [Complex.ofReal_re,Matrix.diag] using congrArg Complex.re (hV.2.1.2 i)
  have bs : Real.sqrt (Vperp A VPC).trace.re ≤ B := by apply Real.sqrt_le_iff.mpr; exact ⟨bn,eq_22 A x₀ bnPC VPC hV⟩
  have xs : Real.sqrt (Vpar A VPC).trace.re ≤ 2*X := by apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩; exact te.trans (tr ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) sumBd 2)
  have dist := eq_21 A VPC hV.1
  have dd : frob (VPC-Vpar A VPC) ≤ Real.sqrt 2 * Real.sqrt (Vpar A VPC).trace.re * Real.sqrt (Vperp A VPC).trace.re + (Vperp A VPC).trace.re := by
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp dist
  have bound : frob (VPC-Vpar A VPC) ≤ (2*Real.sqrt 2 + 1)*X*B := calc
    _ ≤ Real.sqrt 2 * (2*X) * B + B^2 := dd.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left xs (Real.sqrt_nonneg _)) bs (Real.sqrt_nonneg _) (by positivity)) (eq_22 A x₀ bnPC VPC hV))
    _ ≤ _ := by nlinarith [mul_nonneg bn (sub_nonneg.mpr sm)]
  have tri : frob (VPC-outer A x₀) ≤ frob (VPC - Vpar A VPC) + frob (Vpar A VPC-outer A x₀) := by simp_rw [frobNorm21]; simpa using norm_add_le (VPC-Vpar A VPC) (Vpar A VPC-outer A x₀)
  change (2*C+2*Real.sqrt 2+1)*X*B < _ at hbad
  change 2*C*X*B < _; linarith
end PhaseCut.Stable
