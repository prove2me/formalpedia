-- Prove2me | solution 1 for RelSmoothFOM.DOptimal.grad_dOptObj
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:41.536429+00:00
-- url     : https://prove2.me/submissions/435620ad-fe51-46a3-a8ea-2e32501b94b8

import Mathlib
import Definitions.hex_f5.hex_93.Def_RelSmoothFOM_DOptimal_Setting

open RelSmoothFOM.DOptimal

private lemma det_one_add_deriv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  have hp := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det.hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at hp
  simpa [eval_det, ← Matrix.smul_eq_mul_diagonal] using hp

private lemma neg_log_det_deriv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℝ => -Real.log (A + t • B).det) (-(A⁻¹ * B).trace) 0 := by
  have hfac (t : ℝ) : (A + t • B).det = A.det * (1 + t • (A⁻¹ * B)).det := by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA)]
  have hd : HasDerivAt (fun t : ℝ => (A + t • B).det) (A.det * (A⁻¹ * B).trace) 0 := by
    simp_rw [hfac]
    exact (det_one_add_deriv (A⁻¹ * B)).const_mul A.det
  simpa [mul_div_cancel_left₀ _ hA] using! (hd.log (by simpa using hA)).neg

theorem solution {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (hH : H.rank = m) (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    DifferentiableAt ℝ (dOptObj H) x ∧
      ∀ v : Fin n → ℝ,
        fderiv ℝ (dOptObj H) x v =
          ∑ j, -(H.transpose * (H * Matrix.diagonal x * H.transpose)⁻¹ * H) j j * v j := by
  have hinj : Function.Injective H.vecMul := by
    rw [Matrix.vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin, hH]
  have hpos : (H * Matrix.diagonal x * H.transpose).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.diagonal hx).mul_mul_conjTranspose_same hinj
  have hne := hpos.det_pos.ne'
  have hs : ContDiff ℝ 1 (fun y : Fin n → ℝ => (H * Matrix.diagonal y * H.transpose).det) := by
    simp only [Matrix.det_apply', Matrix.mul_apply (N := H.transpose), Matrix.mul_diagonal]
    fun_prop
  have hf : DifferentiableAt ℝ (dOptObj H) x :=
    (((hs.differentiable one_ne_zero) x).log hne).neg
  refine ⟨hf, fun v => ?_⟩
  apply (hf.hasFDerivAt.hasLineDerivAt v).unique
  have hdiag (t : ℝ) : Matrix.diagonal (x + t • v) =
      Matrix.diagonal x + Matrix.diagonal (t • v) := (Matrix.diagonal_add x (t • v)).symm
  unfold HasLineDerivAt dOptObj
  simp only [hdiag, Matrix.diagonal_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have hd := neg_log_det_deriv _ (H * Matrix.diagonal v * H.transpose) hne
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hd
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Finset.sum_neg_distrib,
    neg_mul] using hd
