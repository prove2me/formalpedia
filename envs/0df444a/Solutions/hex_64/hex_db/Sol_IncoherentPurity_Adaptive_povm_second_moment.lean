-- Prove2me | solution 1 for IncoherentPurity.Adaptive.povm_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:57:36.023832+00:00
-- url     : https://prove2.me/submissions/90cb18b1-cc84-4b8a-9994-0d3481b63d7b

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

section
open scoped MatrixOrder
lemma aux_pss_factor {d : ℕ} (A : Op d) (hA : A.PosSemidef) : ∃ B : Op d, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, hB⟩
end

variable {d : ℕ}

lemma aux_pss_norm_eq (A : Op d) : ‖A‖ = Real.sqrt (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) := by
  rw [frobenius_norm_def, Real.sqrt_eq_rpow,
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp_rw [Real.rpow_two]

lemma aux_pss_sq (A : Op d) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [aux_pss_norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma aux_pss_cs (X Y : Op d) : (Xᴴ * Y).trace.re ≤ ‖X‖ * ‖Y‖ := by
  rw [aux_pss_norm_eq, aux_pss_norm_eq]
  have h1 : (Xᴴ * Y).trace.re = ∑ p : Fin d × Fin d, (star (X p.1 p.2) * Y p.1 p.2).re := by
    rw [Fintype.sum_prod_type' (f := fun i j => (star (X i j) * Y i j).re)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
  rw [h1]
  calc ∑ p : Fin d × Fin d, (star (X p.1 p.2) * Y p.1 p.2).re
      ≤ ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma aux_pss_abs_cs (X Y : Op d) : |(Xᴴ * Y).trace.re| ≤ ‖X‖ * ‖Y‖ := by
  rw [abs_le]
  refine ⟨?_, aux_pss_cs X Y⟩
  have := aux_pss_cs (-X) Y
  rw [conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, norm_neg] at this
  linarith

lemma aux_pss_tr_nonneg (X Y : Op d) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨B, rfl⟩ := aux_pss_factor X hX
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same B).trace_nonneg).1

lemma aux_pss_herm_sq (A : Op d) (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A * A).trace.re := by
  rw [aux_pss_sq, hA.eq]

lemma aux_pss_mono (A D : Op d) (hA : A.PosSemidef) (hD : D.PosSemidef) : ‖A‖ ≤ ‖A + D‖ := by
  have h1 := aux_pss_herm_sq A hA.isHermitian
  have h2 := aux_pss_herm_sq (A + D) (hA.add hD).isHermitian
  have e : ((A + D) * (A + D)).trace.re = (A * A).trace.re + (A * D).trace.re +
      (D * A).trace.re + (D * D).trace.re := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have := aux_pss_tr_nonneg A D hA hD
  have := aux_pss_tr_nonneg D A hD hA
  have := aux_pss_tr_nonneg D D hD hD
  have hsq : ‖A‖ ^ 2 ≤ ‖A + D‖ ^ 2 := by rw [h1, h2, e]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

lemma aux_pss_diff (X Y : Op d) (hX : X.PosSemidef) (hY : Y.PosSemidef) : ‖X - Y‖ ≤ ‖X + Y‖ := by
  have hXY : (X - Y).IsHermitian := hX.isHermitian.sub hY.isHermitian
  have h1 := aux_pss_herm_sq (X - Y) hXY
  have h2 := aux_pss_herm_sq (X + Y) (hX.add hY).isHermitian
  have e1 : ((X - Y) * (X - Y)).trace.re = (X * X).trace.re - (X * Y).trace.re -
      (Y * X).trace.re + (Y * Y).trace.re := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  have e2 : ((X + Y) * (X + Y)).trace.re = (X * X).trace.re + (X * Y).trace.re +
      (Y * X).trace.re + (Y * Y).trace.re := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have := aux_pss_tr_nonneg X Y hX hY
  have := aux_pss_tr_nonneg Y X hY hX
  have hsq : ‖X - Y‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by rw [h1, h2, e1, e2]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

lemma aux_pss_one : ‖(1 : Op d)‖ = Real.sqrt d := by
  have h := aux_pss_sq (1 : Op d)
  simp only [conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma aux_pss_trsq (P : Op d) (hP : P.PosSemidef) : (P * P).trace.re ≤ (P.trace.re) ^ 2 := by
  obtain ⟨B, rfl⟩ := aux_pss_factor P hP
  rw [← aux_pss_herm_sq _ hP.isHermitian, ← aux_pss_sq B]
  have := frobenius_norm_mul Bᴴ B
  rw [frobenius_norm_conjTranspose] at this
  have h0 : ‖Bᴴ * B‖ ^ 2 ≤ (‖B‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [h0]

lemma aux_pss_wcs (M P : Op d) (hM : M.IsHermitian) (hP : P.PosSemidef) :
    ((M * P).trace.re) ^ 2 ≤ P.trace.re * (M * M * P).trace.re := by
  obtain ⟨B, rfl⟩ := aux_pss_factor P hP
  have e1 : ((Bᴴ)ᴴ * (M * Bᴴ)).trace = (M * (Bᴴ * B)).trace := by
    rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have e2 : ‖Bᴴ‖ ^ 2 = (Bᴴ * B).trace.re := by
    rw [aux_pss_sq, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have e3 : ‖M * Bᴴ‖ ^ 2 = (M * M * (Bᴴ * B)).trace.re := by
    rw [aux_pss_sq, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq]
    have : B * M * (M * Bᴴ) = B * (M * M * Bᴴ) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (M * M)]
  have hcs := aux_pss_abs_cs Bᴴ (M * Bᴴ)
  rw [e1] at hcs
  rw [← e2, ← e3, ← mul_pow]
  calc ((M * (Bᴴ * B)).trace.re) ^ 2 = |(M * (Bᴴ * B)).trace.re| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hcs 2

lemma aux_pss_pert_herm (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).IsHermitian := by
  unfold perturbation Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_smul, (E.hermitian i).eq]
  simp

lemma aux_pss_pert_trace (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).trace = 0 := by
  unfold perturbation
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.trace_smul, E.traceless i, smul_zero]

lemma aux_pss_dot (E : Encoding d) (θ η : Vec (gaussDim d)) :
    (perturbation E θ * perturbation E η).trace.re = dot θ η := by
  simp only [perturbation, Finset.sum_mul_sum, smul_mul_smul, trace_sum, trace_smul,
    Complex.re_sum, Complex.smul_re, E.orthonormal]
  simp [dot, mul_ite, Finset.sum_ite_eq]

lemma aux_pss_normSq (E : Encoding d) (θ : Vec (gaussDim d)) :
    normSq θ = ‖perturbation E θ‖ ^ 2 := by
  rw [aux_pss_herm_sq _ (aux_pss_pert_herm E θ), aux_pss_dot]; rfl

lemma aux_pss_sqrt (E : Encoding d) (θ : Vec (gaussDim d)) :
    Real.sqrt (normSq θ) = ‖perturbation E θ‖ := by
  rw [aux_pss_normSq E θ, Real.sqrt_sq (norm_nonneg _)]

theorem solution {d : ℕ} (E : Encoding d) (u z : Vec (gaussDim d))
    (hz : ((1 : Op d) + perturbation E z).PosSemidef) :
  dot u z ^ 2 ≤ (d : ℝ) * (normSq u +
    dot (fun i => (E.basis i * (perturbation E u * perturbation E u)).trace.re) z) := by
  set Mu := perturbation E u
  set Mz := perturbation E z
  have h := aux_pss_wcs Mu (1 + Mz) (aux_pss_pert_herm E u) hz
  have htru : Mu.trace = 0 := aux_pss_pert_trace E u
  have htrz : Mz.trace = 0 := aux_pss_pert_trace E z
  have e1 : (Mu * (1 + Mz)).trace.re = dot u z := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htru, Complex.add_re, aux_pss_dot]
    simp
  have e2 : (1 + Mz).trace.re = d := by
    simp [Matrix.trace_add, htrz]
  have e3 : (Mz * (Mu * Mu)).trace.re =
      dot (fun i => (E.basis i * (Mu * Mu)).trace.re) z := by
    simp only [Mz, perturbation, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc,
      Matrix.trace_smul, Complex.re_sum, Complex.smul_re, dot, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e4 : (Mu * Mu * (1 + Mz)).trace.re = normSq u +
      dot (fun i => (E.basis i * (Mu * Mu)).trace.re) z := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re, aux_pss_dot,
      Matrix.trace_mul_comm, e3]
    rfl
  rw [e1, e2, e4] at h
  exact h
