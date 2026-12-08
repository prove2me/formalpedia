-- Prove2me | solution 1 for DHRUniq.traceNorm_partialTrace_le
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T17:54:37.016126+00:00
-- url     : https://prove2.me/submissions/726e1e45-7638-400a-b33d-d6ea75cc24f3

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix
open scoped MatrixOrder ComplexOrder
open WildeQIT (IsDensityOperator traceNorm partialTraceRight)

private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]

private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

private lemma trace_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]

private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1

private lemma traceNorm_eq_sum_abs_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal (fun i => |hA.eigenvalues i|)
      (fun i => abs_nonneg _))
  have hP_sq : P * P = Aᴴ * A := by
    rw [hA.eq, hspec]
    dsimp only [P, D]
    calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, abs_mul_abs_self]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = P := by
    have hP0 : (0 : Matrix n n ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hM0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
    exact (CFC.sqrt_eq_iff (Aᴴ * A) P hM0 hP0).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal]
  simp

private lemma jordan_decomp_hermitian {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P - Q ∧
      (P.trace + Q.trace).re = traceNorm A := by
  let U := hA.eigenvectorUnitary
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  let Q : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · exact posSemidef_conj_unitary U
      (posSemidef_diagonal_ofReal (fun i => max (hA.eigenvalues i) 0) (fun _ => le_max_right _ _))
  · exact posSemidef_conj_unitary U
      (posSemidef_diagonal_ofReal (fun i => max (-hA.eigenvalues i) 0) (fun _ => le_max_right _ _))
  · conv_lhs => rw [spectral_decomp hA]
    dsimp only [U, P, Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (hA.eigenvalues i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
  · rw [traceNorm_eq_sum_abs_eigenvalues hA]
    dsimp only [P, Q]
    rw [trace_conj_unitary, trace_conj_unitary, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (hA.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring

private lemma traceNorm_le_trace_add_of_sub {n : Type} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℂ} (hB : B.PosSemidef) (hC : C.PosSemidef) :
    traceNorm (B - C) ≤ (B.trace + C.trace).re := by
  have hBC : (B - C).IsHermitian := hB.isHermitian.sub hC.isHermitian
  rw [traceNorm_eq_sum_abs_eigenvalues hBC]
  let U := hBC.eigenvectorUnitary
  have hdiag : (U : Matrix n n ℂ)ᴴ * (B - C) * (U : Matrix n n ℂ) =
      Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
    have hspec := spectral_decomp hBC
    calc (U : Matrix n n ℂ)ᴴ * (B - C) * (U : Matrix n n ℂ)
        = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
            (U : Matrix n n ℂ) := by rw [← hspec]
      _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
  let B' : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)
  let C' : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * C * (U : Matrix n n ℂ)
  have hB'_psd : B'.PosSemidef := by
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hB
    have h2 : B' = (CFC.sqrt B * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt B * (U : Matrix n n ℂ)) := by
      dsimp only [B']; conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hC'_psd : C'.PosSemidef := by
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hC
    have h2 : C' = (CFC.sqrt C * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt C * (U : Matrix n n ℂ)) := by
      dsimp only [C']; conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsub' : B' - C' = Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
    dsimp only [B', C']
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
  have hstep : ∀ i : n, |hBC.eigenvalues i| ≤ (B' i i).re + (C' i i).re := by
    intro i
    have heq : (hBC.eigenvalues i : ℂ) = B' i i - C' i i := by
      have := congr_fun (congr_fun hsub' i) i
      simpa using this.symm
    have hre : hBC.eigenvalues i = (B' i i).re - (C' i i).re := by
      have := congr_arg Complex.re heq
      simpa using this
    have hb := posSemidef_diag_re_nonneg hB'_psd i
    have hc := posSemidef_diag_re_nonneg hC'_psd i
    rw [hre, abs_le]
    constructor <;> linarith
  calc ∑ i, |hBC.eigenvalues i|
      ≤ ∑ i, ((B' i i).re + (C' i i).re) := Finset.sum_le_sum fun i _ => hstep i
    _ = (B'.trace + C'.trace).re := by
        simp [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib]
    _ = (B.trace + C.trace).re := by
        rw [trace_conjTranspose_unitary U B, trace_conjTranspose_unitary U C]

private lemma partialTraceRight_sub {a b : Type} [Fintype b]
    (X Y : Matrix (a × b) (a × b) ℂ) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext i j
  simp [partialTraceRight, Finset.sum_sub_distrib]

private lemma partialTraceRight_trace {a b : Type} [Fintype a] [Fintype b]
    (X : Matrix (a × b) (a × b) ℂ) :
    (partialTraceRight X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type]

private lemma partialTraceRight_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {P : Matrix (a × b) (a × b) ℂ} (hP : P.PosSemidef) :
    (partialTraceRight P).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hP
  let S := CFC.sqrt P
  let Sk : b → Matrix (a × b) a ℂ := fun k z i => S z (i, k)
  have hsum : partialTraceRight P = ∑ k : b, (Sk k)ᴴ * Sk k := by
    ext i j
    simp only [partialTraceRight, Matrix.of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hP_entry := congr_fun (congr_fun h1 (i, k)) (j, k)
    rw [hP_entry]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hsum]
  refine Finset.sum_induction (fun k => (Sk k)ᴴ * Sk k) (fun M => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => ?_)
  exact Matrix.posSemidef_conjTranspose_mul_self (Sk k)

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (σ ρ : Matrix (a × b) (a × b) ℂ)
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) :
    traceNorm (partialTraceRight σ - partialTraceRight ρ) ≤ traceNorm (σ - ρ) := by
  have hH : (σ - ρ).IsHermitian := hσ.1.isHermitian.sub hρ.1.isHermitian
  obtain ⟨P, Q, hP, hQ, hPQ, htr⟩ := jordan_decomp_hermitian hH
  have hptr : partialTraceRight σ - partialTraceRight ρ =
      partialTraceRight P - partialTraceRight Q := by
    rw [← partialTraceRight_sub, hPQ, partialTraceRight_sub]
  rw [hptr, ← htr]
  calc traceNorm (partialTraceRight P - partialTraceRight Q)
      ≤ ((partialTraceRight P).trace + (partialTraceRight Q).trace).re :=
        traceNorm_le_trace_add_of_sub (partialTraceRight_posSemidef hP)
          (partialTraceRight_posSemidef hQ)
    _ = (P.trace + Q.trace).re := by
        rw [partialTraceRight_trace, partialTraceRight_trace]
