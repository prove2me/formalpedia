-- Prove2me | solution 1 for PhaseCut.Stable.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:49:42.740484+00:00
-- url     : https://prove2.me/submissions/301db1cc-b399-4b3b-a0f5-8954b7afbad3

import Mathlib
import Definitions.hex_c3.hex_a8.Def_PhaseCut_Stable_Defs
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
private lemma sqTrace21 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ‖X‖^2 = (Xᴴ * X).trace.re := by
  rw [←frobNorm21,frob,Real.sq_sqrt (by positivity),Matrix.trace,Complex.re_sum,Finset.sum_comm]
  simp [Matrix.mul_apply,Matrix.diag,Complex.re_sum,Matrix.conjTranspose_apply,←Complex.normSq_eq_conj_mul_self,Complex.sq_norm]

/-- **(21)**, proof of Lemma A.1 (p. 24). For every `V ⪰ 0`, with `V^∥ = AA† V AA†` and
`V^⊥ = (I − AA†) V (I − AA†)`,
`‖V − V^∥‖₂² ≤ (√2 √(Tr V^∥) √(Tr V^⊥) + Tr V^⊥)²`. -/
theorem _root_.solution {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V.PosSemidef) :
    frob (V - Vpar A V) ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (Vpar A V).trace.re * Real.sqrt (Vperp A V).trace.re
        + (Vperp A V).trace.re) ^ 2 := by
  classical
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hV.nonneg
  change V = Wᴴ * W at hW
  let P := projRange A
  let Q := 1-P
  let L := W*P
  let R := W*Q
  let C := Lᴴ*R
  have ph : Pᴴ = P := projHerm21 A
  have qh : Qᴴ = Q := by simp [Q,ph]
  have qp : Q*P=0 := by simp [Q,sub_mul,P,projSquare21]
  have pa : Vpar A V = Lᴴ*L := by simp [Vpar,L,P,projHerm21,hW,Matrix.mul_assoc]
  have pe : Vperp A V = Rᴴ*R := by change Q * V * Q = (W*Q)ᴴ*(W*Q); simp [hW,qh,Matrix.mul_assoc]
  have dec : V - Vpar A V = (C + Cᴴ) + Rᴴ * R := by
    rw [pa]; dsimp only [C,L,R]; simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,ph,qh,hW]; dsimp only [Q]; noncomm_ring
  have rz : R * Lᴴ = 0 := by dsimp only [R,L]; rw [Matrix.conjTranspose_mul,ph,←Matrix.mul_assoc _ P,Matrix.mul_assoc W Q,qp,mul_zero,zero_mul]
  have cc : C*C = 0 := by dsimp only [C]; rw [Matrix.mul_assoc,←Matrix.mul_assoc R,rz,zero_mul,mul_zero]
  have ch : Cᴴ*Cᴴ = 0 := by simpa using congrArg Matrix.conjTranspose cc
  have cross : ‖C+Cᴴ‖ ^2 = 2*‖C‖^2 := by
    rw [sqTrace21,sqTrace21,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_mul,mul_add,mul_add,cc,ch,add_zero,zero_add,Matrix.trace_add,Matrix.trace_mul_comm C,Complex.add_re]; ring
  have crossN : ‖C+Cᴴ‖ = Real.sqrt 2 * ‖C‖ := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg C),norm_nonneg (C+Cᴴ),show (Real.sqrt 2 * ‖C‖)^2 = 2*‖C‖^2 by rw [mul_pow,Real.sq_sqrt (by norm_num)]]
  have cb : ‖C‖ ≤ ‖L‖*‖R‖ := by simpa [C] using Matrix.frobenius_norm_mul Lᴴ R
  have rb : ‖Rᴴ*R‖ ≤ ‖R‖^2 := by simpa [pow_two] using Matrix.frobenius_norm_mul Rᴴ R
  have ln : Real.sqrt (Vpar A V).trace.re = ‖L‖ := by rw [pa,←sqTrace21,Real.sqrt_sq (norm_nonneg _)]
  have rn : Real.sqrt (Vperp A V).trace.re = ‖R‖ := by rw [pe,←sqTrace21,Real.sqrt_sq (norm_nonneg _)]
  rw [frobNorm21,dec,ln,rn,pe,←sqTrace21]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [crossN,mul_assoc]; exact add_le_add (mul_le_mul_of_nonneg_left cb (Real.sqrt_nonneg _)) rb
end PhaseCut.Stable
