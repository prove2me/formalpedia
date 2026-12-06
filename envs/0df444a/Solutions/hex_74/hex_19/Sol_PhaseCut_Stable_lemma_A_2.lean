-- Prove2me | solution 1 for PhaseCut.Stable.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:08:18.676479+00:00
-- url     : https://prove2.me/submissions/3b6cf855-8461-40f9-8202-80aadca3cf73

import Mathlib
import Definitions.hex_c3.hex_a8.Def_PhaseCut_Stable_Defs
import Theorems.hex_af.hex_02.Thm_PhaseCut_Stable_eq_22
namespace PhaseCut.Stable

open Matrix
open scoped ComplexOrder


open scoped Matrix MatrixOrder ComplexOrder
private lemma projectorHerm {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) : (projRange A)ᴴ = projRange A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp only [projRange,LinearEquiv.apply_symm_apply]
  exact (LinearMap.range A.toEuclideanLin).starProjection_isSymmetric.adjoint_eq

/-- **Lemma A.2** (p. 25). If `V_PC` minimizes (13) for `b = |Ax₀| + b_{n,PC}`, and
`b_{n,PL,i} = √(V^∥_{PC,ii}) − |Ax₀|ᵢ`, then `‖b_{n,PL}‖₂ ≤ 2 ‖b_{n,PC}‖₂`. -/
theorem _root_.solution {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) (x₀ : Fin p → ℂ) (bnPC : Fin n → ℝ)
    (VPC : Matrix (Fin n) (Fin n) ℂ) (hV : IsMin13 A (absAx A x₀ + bnPC) VPC) :
    vnorm (fun i => Real.sqrt (Vpar A VPC i i).re - absAx A x₀ i) ≤ 2 * vnorm bnPC := by
  classical
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hV.1.nonneg
  change VPC=Wᴴ*W at hW
  let P := projRange A
  let Q := 1-P
  let L := W*P
  let R := W*Q
  have ph : Pᴴ=P := projectorHerm A
  have qh : Qᴴ=Q := by simp [Q,ph]
  have pa : Vpar A VPC=Lᴴ*L := by simp [Vpar,L,P,projectorHerm,hW,Matrix.mul_assoc]
  have pe : Vperp A VPC=Rᴴ*R := by change Q*VPC*Q=(W*Q)ᴴ*(W*Q); simp [hW,qh,Matrix.mul_assoc]
  let col (Z : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => Z j i)
  have normcol (Z : Matrix (Fin n) (Fin n) ℂ) (i) : ‖col Z i‖ = Real.sqrt ((Zᴴ*Z) i i).re := by
    simp [col,EuclideanSpace.norm_eq,Matrix.mul_apply,Complex.re_sum,Matrix.conjTranspose_apply,Complex.sq_norm,←Complex.normSq_eq_conj_mul_self]
  have vv (b : Fin n → ℝ) : vnorm b = ‖WithLp.toLp 2 b‖ := by simp [vnorm,EuclideanSpace.norm_eq,Real.norm_eq_abs]
  have wp (i) : ‖col W i‖ = |(absAx A x₀+bnPC) i| := by rw [normcol,←hW,hV.2.1.2 i,Complex.ofReal_re,Real.sqrt_sq_eq_abs]
  have cmp (i) : |Real.sqrt (Vpar A VPC i i).re - absAx A x₀ i| ≤ ‖col R i‖ + |bnPC i| := by
    have id : col W i - col L i = col R i := by ext j; change W j i - (W*P) j i = (W*(1-P)) j i; simp [mul_sub]
    have h := abs_norm_sub_norm_le (col W i) (col L i); rw [id,abs_sub_comm] at h
    have b := abs_norm_sub_norm_le ((absAx A x₀+bnPC) i) (absAx A x₀ i)
    simp only [Real.norm_eq_abs,Pi.add_apply,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ absAx A x₀ i from norm_nonneg _)] at b
    rw [pa,←normcol]; calc
      _ ≤ |‖col L i‖ - ‖col W i‖| + |‖col W i‖ - absAx A x₀ i| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h (by simpa [wp] using b)
  let r := fun i => ‖col R i‖
  let b := fun i => |bnPC i|
  have rb : vnorm r ≤ vnorm bnPC := by
    have e : vnorm r ^2 = (Vperp A VPC).trace.re := by
      rw [vnorm, Real.sq_sqrt (by positivity), pe, Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      change ‖col R i‖ ^ 2 = ((Rᴴ * R) i i).re
      rw [normcol, Real.sq_sqrt (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self R).diag_nonneg).1]
    exact (sq_le_sq₀ (show 0 ≤ vnorm r from Real.sqrt_nonneg _) (show 0 ≤ vnorm bnPC from Real.sqrt_nonneg _)).mp (e.trans_le (eq_22 A x₀ bnPC VPC hV))
  have cmpN : vnorm (fun i => Real.sqrt (Vpar A VPC i i).re - absAx A x₀ i) ≤ vnorm (r+b) := by
    apply Real.sqrt_le_sqrt; apply Finset.sum_le_sum; intro i _; rw [←sq_abs (Real.sqrt _ - _)]; exact pow_le_pow_left₀ (abs_nonneg _) (cmp i) 2
  have tr : vnorm (r+b) ≤ vnorm r + vnorm b := by simpa [vv,WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 r) (WithLp.toLp 2 b)
  have be : vnorm b = vnorm bnPC := by simp [vnorm,b]
  rw [be] at tr; linarith
end PhaseCut.Stable
