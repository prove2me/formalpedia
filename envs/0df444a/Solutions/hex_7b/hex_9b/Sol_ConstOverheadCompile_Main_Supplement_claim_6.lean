-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.claim_6
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:04:56.119811+00:00
-- url     : https://prove2.me/submissions/27782857-11d2-4bd4-b106-37eacc65f88a

import Mathlib
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

open scoped Kronecker Matrix MatrixOrder ComplexOrder

section C6Helpers
open QAlgorithms ConstOverheadCompile.Main
private lemma t9s1_unitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma t9s1_unitary_conjTranspose_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma t9s1_unitary_conjTranspose_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact t9s1_unitary_conjTranspose_mul hU

private lemma t9s1_trace_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, t9s1_unitary_conjTranspose_mul hU, one_mul]

private lemma t9s1_hermitian_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma t9s1_conj_diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [t9s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := t9s1_unitary_mul_conjTranspose hU

private lemma t9s1_conj_diag_mul_conj_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [t9s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma t9s1_traceNorm_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [t9s1_trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma t9s1_traceNorm_eq_trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    t9s1_conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [t9s1_hermitian_spectral hX]
    rw [t9s1_conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, t9s1_trace_conj_unitary hU, Matrix.trace_diagonal,
    t9s1_traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma t9s1_unitary_entry_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [t9s1_unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma t9s1_norm_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ WildeQIT.traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (t9s1_unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) =
      ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [t9s1_hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, t9s1_traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (t9s1_unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma t9s1_re_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ WildeQIT.traceNorm X :=
  (Complex.re_le_norm _).trans (t9s1_norm_trace_unitary_mul_le hX hW)

private lemma t9s1_traceNorm_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  simp [WildeQIT.traceNorm]

private lemma t9s1_traceNorm_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    WildeQIT.traceNorm A = A.trace.re := by
  have h1 : CFC.sqrt (Aᴴ * A) = CFC.abs A := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma t9s1_posSemidef_list_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {l : List (Matrix ι ι ℂ)} (hl : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (hl M (by simp)).add (ih fun N hN => hl N (by simp [hN]))

private lemma t9s1_list_map_kraus_sub {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A B : Matrix ι ι ℂ) :
    (ks.map fun K => K * (A - B) * Kᴴ).sum =
      (ks.map fun K => K * A * Kᴴ).sum - (ks.map fun K => K * B * Kᴴ).sum := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma t9s1_trace_list_map_kraus {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A : Matrix ι ι ℂ) :
    (ks.map fun K => K * A * Kᴴ).sum.trace =
      ((ks.map fun K => Kᴴ * K).sum * A).trace := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
      congr 1
      rw [Matrix.trace_mul_cycle]

private lemma t9s1_trace_mul_conjTranspose_self_re {κ ι : Type} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℂ) :
    (Matrix.trace (M * Mᴴ)).re = ∑ p : κ × ι, ‖M p.1 p.2‖ ^ 2 := by
  have htr : (Matrix.trace (M * Mᴴ)).re = ∑ i : κ, ∑ j : ι, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : M i j * star (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  rw [htr, Fintype.sum_prod_type]

private lemma t9s1_frobenius_cauchy_schwarz {κ ι : Type} [Fintype κ] [Fintype ι]
    (P Q : Matrix κ ι ℂ) :
    ‖Matrix.trace (P * Qᴴ)‖ ≤
      Real.sqrt (Matrix.trace (P * Pᴴ)).re * Real.sqrt (Matrix.trace (Q * Qᴴ)).re := by
  rw [t9s1_trace_mul_conjTranspose_self_re P, t9s1_trace_mul_conjTranspose_self_re Q]
  calc ‖Matrix.trace (P * Qᴴ)‖
      = ‖∑ i : κ, ∑ j : ι, P i j * star (Q i j)‖ := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = ‖∑ p : κ × ι, P p.1 p.2 * star (Q p.1 p.2)‖ := by
          rw [Fintype.sum_prod_type]
    _ ≤ ∑ p : κ × ι, ‖P p.1 p.2 * star (Q p.1 p.2)‖ := norm_sum_le _ _
    _ = ∑ p : κ × ι, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : κ × ι, ‖P p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : κ × ι, ‖Q p.1 p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private lemma t9s1_trace_unitary_mul_frobenius {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Matrix κ κ ℂ} (hS : S ∈ Matrix.unitaryGroup κ ℂ) (M : Matrix κ ι ℂ) :
    (Matrix.trace ((S * M) * (S * M)ᴴ)).re = (Matrix.trace (M * Mᴴ)).re := by
  have h1 : Matrix.trace ((S * M) * (S * M)ᴴ) = Matrix.trace ((S * M)ᴴ * (S * M)) :=
    Matrix.trace_mul_comm _ _
  have h2 : (S * M)ᴴ * (S * M) = Mᴴ * M := by
    calc (S * M)ᴴ * (S * M)
        = Mᴴ * (Sᴴ * S) * M := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [t9s1_unitary_conjTranspose_mul hS, Matrix.mul_one]
  have h3 : Matrix.trace (Mᴴ * M) = Matrix.trace (M * Mᴴ) := Matrix.trace_mul_comm _ _
  rw [h1, h2, h3]

private lemma t9s1_normalize_psd_density {ι : Type} [Fintype ι]
    {M ρ₀ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ₀ : WildeQIT.IsDensityOperator ρ₀) :
    0 ≤ M.trace.re ∧
      ∃ σ : Matrix ι ι ℂ, WildeQIT.IsDensityOperator σ ∧ M = (M.trace.re : ℂ) • σ := by
  have htr_nonneg : 0 ≤ M.trace := hM.trace_nonneg
  have hre_nonneg : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp htr_nonneg).1
  have him_zero : M.trace.im = 0 := (Complex.nonneg_iff.mp htr_nonneg).2.symm
  have htr_coe : (M.trace.re : ℂ) = M.trace := Complex.ext rfl him_zero.symm
  refine ⟨hre_nonneg, ?_⟩
  by_cases hp : M.trace.re = 0
  · refine ⟨ρ₀, hρ₀, ?_⟩
    have htr0 : M.trace = 0 := by rw [← htr_coe, hp]; simp
    have hM0 : M = 0 := hM.trace_eq_zero_iff.mp htr0
    rw [hp]
    simp [hM0]
  · refine ⟨((M.trace.re⁻¹ : ℝ) : ℂ) • M, ?_, ?_⟩
    · refine ⟨hM.smul (Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hre_nonneg, by simp⟩), ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, ← htr_coe]
      norm_cast
      exact inv_mul_cancel₀ hp
    · rw [smul_smul]
      have hmul : (M.trace.re : ℂ) * ((M.trace.re⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hp
      rw [hmul, one_smul]

private theorem t9s1_traceDist_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceDist A A = 0 := by
  simp [WildeQIT.traceDist, WildeQIT.traceNorm]

private theorem t9s1_traceNorm_add_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := t9s1_traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (t9s1_re_trace_unitary_mul_le hX hS) (t9s1_re_trace_unitary_mul_le hY hS)

private theorem t9s1_traceDist_triangle {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    WildeQIT.traceDist A C ≤ WildeQIT.traceDist A B + WildeQIT.traceDist B C := by
  unfold WildeQIT.traceDist
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  exact t9s1_traceNorm_add_le (hA.sub hB) (hB.sub hC)

private theorem t9s1_traceNorm_smul_of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((c : ℂ) • X) = c * WildeQIT.traceNorm X := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  apply le_antisymm
  · obtain ⟨S, hS, hnorm⟩ := t9s1_traceNorm_eq_trace_unitary hcX
    rw [hnorm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (t9s1_re_trace_unitary_mul_le hX hS) hc
  · obtain ⟨S, hS, hnorm⟩ := t9s1_traceNorm_eq_trace_unitary hX
    rw [hnorm]
    calc c * (Matrix.trace (S * X)).re
        = (Matrix.trace (S * ((c : ℂ) • X))).re := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ WildeQIT.traceNorm ((c : ℂ) • X) := t9s1_re_trace_unitary_mul_le hcX hS

private theorem t9s1_isDensityOperator_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ U : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    WildeQIT.IsDensityOperator (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [t9s1_trace_conj_unitary hU, hρ.2]
private theorem t9s1_traceDist_density_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₁ σ₂ : Matrix ι ι ℂ}
    (hσ₁ : WildeQIT.IsDensityOperator σ₁) (hσ₂ : WildeQIT.IsDensityOperator σ₂) :
    WildeQIT.traceDist σ₁ σ₂ ≤ 2 := by
  unfold WildeQIT.traceDist
  rw [sub_eq_add_neg]
  calc WildeQIT.traceNorm (σ₁ + -σ₂)
      ≤ WildeQIT.traceNorm σ₁ + WildeQIT.traceNorm (-σ₂) :=
          t9s1_traceNorm_add_le hσ₁.1.isHermitian hσ₂.1.isHermitian.neg
    _ = WildeQIT.traceNorm σ₁ + WildeQIT.traceNorm σ₂ := by
          rw [t9s1_traceNorm_neg]
    _ = σ₁.trace.re + σ₂.trace.re := by
          rw [t9s1_traceNorm_of_posSemidef hσ₁.1, t9s1_traceNorm_of_posSemidef hσ₂.1]
    _ = 1 + 1 := by rw [hσ₁.2, hσ₂.2, Complex.one_re]
    _ = 2 := by norm_num

end C6Helpers

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

namespace C6

noncomputable def ph (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_ph (θ : ℝ) : ‖ph θ‖ = 1 := by
  unfold ph; exact Complex.norm_exp_ofReal_mul_I θ

lemma ph_mul_star (θ : ℝ) : ph θ * star (ph θ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_ph]; simp

lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma qubits1_eq_iff (y z : Qubits 1) : y = z ↔ y 0 = z 0 :=
  ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩

lemma embed_rot (θ : ℝ) (w : Fin (Gate.ofMatrix1 (rot θ)).arity ↪ Fin 1) :
    embedOp (Gate.ofMatrix1 (rot θ)).mat w =
      Matrix.diagonal (fun x : Qubits 1 => if x 0 then ph θ else 1) := by
  ext y z
  unfold embedOp
  rw [Matrix.of_apply, if_pos (fun a ha => absurd (Set.mem_range.mpr ⟨⟨0, by simp [Gate.ofMatrix1]⟩, Subsingleton.elim _ _⟩) ha)]
  obtain ⟨b, rfl⟩ : ∃ b : Bool, y = fun _ => b := ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨c, rfl⟩ : ∃ c : Bool, z = fun _ => c := ⟨z 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  simp only [Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply, rot,
    Matrix.diagonal_apply, qubits1_eq_iff, ph]

lemma conj_entry {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (ρ : Matrix ι ι ℂ) (a b : ι) :
    (Matrix.diagonal d * ρ * (Matrix.diagonal d)ᴴ) a b = d a * ρ a b * star (d b) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

lemma channel_eq (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 1) (Fin m × Qubits 1) ℂ) :
    (rotCircuit θ).channelRef m ρ =
      Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then ph θ else 1) * ρ *
        (Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then ph θ else 1))ᴴ := by
  unfold AdaptiveCircuit.channelRef rotCircuit
  simp only [AdaptiveCircuit.krausList, List.map_cons, List.map_nil, one_mul, List.sum_singleton]
  rw [embed_rot]
  have hk : ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ
      Matrix.diagonal (fun x : Qubits 1 => if x 0 then ph θ else 1)) =
      Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then ph θ else 1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1; ext a; simp
  rw [hk]

/-- The key matrix identity: the mixture minus the target equals `|γ| (VρV† − Dρ)`. -/
lemma mix_identity (x y z : ℝ) (p : ℝ) (γ u : ℂ)
    (hγ : γ = ((1 - p : ℝ) : ℂ) * ph x + (p : ℂ) * ph y - ph z)
    (hγu : ((‖γ‖ : ℝ) : ℂ) * u = γ) (hu : u * star u = 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (bit : ι → Bool) (ρ : Matrix ι ι ℂ) :
    (((1 - p : ℝ) : ℂ) • (Matrix.diagonal (fun a => if bit a then ph x else 1) * ρ *
        (Matrix.diagonal (fun a => if bit a then ph x else 1))ᴴ) +
      (p : ℂ) • (Matrix.diagonal (fun a => if bit a then ph y else 1) * ρ *
        (Matrix.diagonal (fun a => if bit a then ph y else 1))ᴴ)) -
      Matrix.diagonal (fun a => if bit a then ph z else 1) * ρ *
        (Matrix.diagonal (fun a => if bit a then ph z else 1))ᴴ =
    ((‖γ‖ : ℝ) : ℂ) • (Matrix.diagonal (fun a => if bit a then u else 1) * ρ *
        (Matrix.diagonal (fun a => if bit a then u else 1))ᴴ -
      (Matrix.diagonal (fun a => if bit a then 0 else 1) * ρ *
          (Matrix.diagonal (fun a => if bit a then 0 else 1))ᴴ +
        Matrix.diagonal (fun a => if bit a then 1 else 0) * ρ *
          (Matrix.diagonal (fun a => if bit a then 1 else 0))ᴴ)) := by
  have hx := ph_mul_star x
  have hy := ph_mul_star y
  have hz := ph_mul_star z
  have hsγ : star γ = ((1 - p : ℝ) : ℂ) * star (ph x) + (p : ℂ) * star (ph y) - star (ph z) := by
    rw [hγ]; simp [star_sub, star_add, star_mul', Complex.conj_ofReal]
  have hγu' : ((‖γ‖ : ℝ) : ℂ) * star u = star γ := by
    simpa [star_mul', Complex.conj_ofReal] using congrArg star hγu
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conj_entry]
  push_cast at hγ hsγ ⊢
  cases ha : bit a <;> cases hb : bit b <;> simp only [ite_true, ite_false, Bool.false_eq_true,
    star_one, star_zero]
  · ring
  · linear_combination (-ρ a b) * hsγ + (-ρ a b) * hγu'
  · linear_combination (-ρ a b) * hγ + (-ρ a b) * hγu
  · linear_combination ((1 - (p : ℂ)) * ρ a b) * hx + ((p : ℂ) * ρ a b) * hy - (ρ a b) * hz
      - (((‖γ‖ : ℝ) : ℂ) * ρ a b) * hu

lemma gamma_bound_two (x y z p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ‖((1 - p : ℝ) : ℂ) * ph x + (p : ℂ) * ph y - ph z‖ ≤ 2 := by
  calc ‖((1 - p : ℝ) : ℂ) * ph x + (p : ℂ) * ph y - ph z‖
      ≤ ‖((1 - p : ℝ) : ℂ) * ph x‖ + ‖(p : ℂ) * ph y‖ + ‖ph z‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = (1 - p) + p + 1 := by
        rw [norm_mul, norm_mul, norm_ph, norm_ph, norm_ph, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp0]; ring
    _ = 2 := by ring

lemma gamma_bound_sq (j : ℤ) (h p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖((1 - p : ℝ) : ℂ) * ph ((j : ℝ) * h) + (p : ℂ) * ph (((j : ℝ) + 1) * h) -
        ph (((j : ℝ) + p) * h)‖ ≤ 2 * h ^ 2 := by
  have e1 : ph (((j : ℝ) + 1) * h) = ph ((j : ℝ) * h) * ph h := by
    rw [← ph_add]; congr 1; ring
  have e2 : ph (((j : ℝ) + p) * h) = ph ((j : ℝ) * h) * ph (p * h) := by
    rw [← ph_add]; congr 1; ring
  set X : ℂ := (h : ℂ) * Complex.I
  set Y : ℂ := ((p * h : ℝ) : ℂ) * Complex.I
  have hX : ph h = Complex.exp X := rfl
  have hY : ph (p * h) = Complex.exp Y := rfl
  have hnX : ‖X‖ = h := by simp [X, Complex.norm_real, abs_of_nonneg h0]
  have hnY : ‖Y‖ = p * h := by
    simp [Y, Complex.norm_real, abs_of_nonneg hp0, abs_of_nonneg h0]
  have hYX : Y = (p : ℂ) * X := by simp only [X, Y]; push_cast; ring
  have key : ((1 - p : ℝ) : ℂ) * ph ((j : ℝ) * h) + (p : ℂ) * ph (((j : ℝ) + 1) * h) -
        ph (((j : ℝ) + p) * h) =
      ph ((j : ℝ) * h) * ((p : ℂ) * (Complex.exp X - 1 - X) - (Complex.exp Y - 1 - Y)) := by
    rw [e1, e2, hX, hY, hYX]; push_cast; ring
  rw [key, norm_mul, norm_ph, one_mul]
  have bX := Complex.norm_exp_sub_one_sub_id_le (x := X) (by rw [hnX]; exact h1)
  have bY := Complex.norm_exp_sub_one_sub_id_le (x := Y)
    (by rw [hnY]; nlinarith)
  rw [hnX] at bX; rw [hnY] at bY
  calc ‖(p : ℂ) * (Complex.exp X - 1 - X) - (Complex.exp Y - 1 - Y)‖
      ≤ ‖(p : ℂ) * (Complex.exp X - 1 - X)‖ + ‖Complex.exp Y - 1 - Y‖ := norm_sub_le _ _
    _ = p * ‖Complex.exp X - 1 - X‖ + ‖Complex.exp Y - 1 - Y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
    _ ≤ p * h ^ 2 + (p * h) ^ 2 := by gcongr
    _ ≤ 2 * h ^ 2 := by nlinarith [sq_nonneg h, mul_nonneg hp0 (sq_nonneg h)]

end C6

open C6 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∀ j : ℤ, ∀ p : ℝ, 0 ≤ p → p < 1 →
      let h := 2 * Real.pi / (D : ℝ)
      DiamondClose (fun m ρ =>
        (((1 - p : ℝ) : ℂ) • (rotCircuit ((j : ℝ) * h)).channelRef m ρ) +
        ((p : ℂ) • (rotCircuit (((j : ℝ) + 1) * h)).channelRef m ρ))
        (rotCircuit (((j : ℝ) + p) * h)).channelRef (C / (D : ℝ) ^ 2) := by
  refine ⟨400, by norm_num, fun D hD j p hp0 hp1 => ?_⟩
  intro h m ρ hρ
  simp only [channel_eq]
  set γ : ℂ := ((1 - p : ℝ) : ℂ) * ph ((j : ℝ) * h) + (p : ℂ) * ph (((j : ℝ) + 1) * h) -
    ph (((j : ℝ) + p) * h) with hγ
  set u : ℂ := if γ = 0 then 1 else γ / ((‖γ‖ : ℝ) : ℂ) with hu_def
  have hγu : ((‖γ‖ : ℝ) : ℂ) * u = γ := by
    by_cases h0 : γ = 0
    · simp [hu_def, h0]
    · have hn : ((‖γ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      simp only [hu_def, if_neg h0]; field_simp
  have hnu : ‖u‖ = 1 := by
    by_cases h0 : γ = 0
    · simp [hu_def, h0]
    · simp only [hu_def, if_neg h0, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnu]; simp
  unfold WildeQIT.traceDist
  rw [mix_identity _ _ _ p γ u hγ hγu hu (fun a : Fin m × Qubits 1 => a.2 0) ρ]
  -- the two density operators
  set V : Matrix (Fin m × Qubits 1) (Fin m × Qubits 1) ℂ :=
    Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then u else 1)
  set Pf : Matrix (Fin m × Qubits 1) (Fin m × Qubits 1) ℂ :=
    Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then 0 else 1)
  set Pt : Matrix (Fin m × Qubits 1) (Fin m × Qubits 1) ℂ :=
    Matrix.diagonal (fun a : Fin m × Qubits 1 => if a.2 0 then 1 else 0)
  have hV : V ∈ Matrix.unitaryGroup (Fin m × Qubits 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext a
    by_cases ha : a.2 0 <;> simp [ha] <;> exact hu
  have hd1 : WildeQIT.IsDensityOperator (V * ρ * Vᴴ) := t9s1_isDensityOperator_conj_unitary hρ hV
  have hd2 : WildeQIT.IsDensityOperator (Pf * ρ * Pfᴴ + Pt * ρ * Ptᴴ) := by
    refine ⟨(hρ.1.mul_mul_conjTranspose_same Pf).add (hρ.1.mul_mul_conjTranspose_same Pt), ?_⟩
    rw [← hρ.2, Matrix.trace_add]
    simp only [Matrix.trace, Matrix.diag, Pf, Pt, conj_entry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.2 0 <;> simp [ha]
  have hH : (V * ρ * Vᴴ - (Pf * ρ * Pfᴴ + Pt * ρ * Ptᴴ)).IsHermitian :=
    hd1.1.isHermitian.sub hd2.1.isHermitian
  have h2 := t9s1_traceDist_density_le_two hd1 hd2
  unfold WildeQIT.traceDist at h2
  rw [t9s1_traceNorm_smul_of_nonneg (norm_nonneg γ) hH]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hγ2 : 2 * ‖γ‖ ≤ 400 / (D : ℝ) ^ 2 := by
    by_cases hD7 : (D : ℝ) ≤ 6
    · have hb := gamma_bound_two ((j : ℝ) * h) (((j : ℝ) + 1) * h) (((j : ℝ) + p) * h) p hp0 hp1
      rw [← hγ] at hb
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · have hh0 : 0 ≤ h := by positivity
      have hh1 : h ≤ 1 := by
        show 2 * Real.pi / (D : ℝ) ≤ 1
        have h6 : 6 < D := by exact_mod_cast (not_le.mp hD7)
        have h7 : (7 : ℝ) ≤ D := by exact_mod_cast h6
        rw [div_le_one hDpos]; linarith
      have hb := gamma_bound_sq j h p hp0 hp1 hh0 hh1
      rw [← hγ] at hb
      have hhD : h * (D : ℝ) = 2 * Real.pi := by
        show 2 * Real.pi / (D : ℝ) * D = 2 * Real.pi; field_simp
      rw [le_div_iff₀ (by positivity)]
      have : h ^ 2 * (D : ℝ) ^ 2 = 4 * Real.pi ^ 2 := by rw [← mul_pow, hhD]; ring
      nlinarith
  nlinarith [norm_nonneg γ]

