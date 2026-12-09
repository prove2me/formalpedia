-- Prove2me | solution 1 for QCapNoEncoding.coherentInfo_data_processing
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T19:36:06.316852+00:00
-- url     : https://prove2.me/submissions/e86da602-ba5c-42b8-be79-c6a78493f2bd

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix Filter Topology
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace CoherentInfoDPI

/-! ## Section 1: Basic matrix, spectral, and entropy helpers -/

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact star_mul_self_nonneg _

private lemma posSemidef_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma real_smul_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • M).PosDef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma posDef_add_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx)

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

private lemma spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hspec := hM.spectral_theorem
  ext i j
  have hij := congr_fun (congr_fun hspec i) j
  rw [hij]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, smul_eq_mul,
    Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma cfc_spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hcfc : cfc f M =
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues) *
        (star hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [hM.cfc_eq]; rfl
  ext i j
  have hij := congr_fun (congr_fun hcfc i) j
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
    vecMulVec_apply, smul_eq_mul, Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma eigenvector_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k l : ι) :
    star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma trace_cfc_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) := by
  rw [cfc_spectral_sum hM f, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hM k k]; simp

private lemma entropy_eq_sum_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy M = (∑ k : ι, Real.negMulLog (hM.eigenvalues k)) / Real.log 2 := by
  unfold entropy
  rw [trace_cfc_eq_sum hM Real.negMulLog, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma sum_eigenvalues_eq_trace_re {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∑ k : ι, hM.eigenvalues k = M.trace.re := by
  rw [hM.trace_eq_sum_eigenvalues]; simp

private lemma cfc_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (∑ k ∈ s, (c k : ℂ) • proj (u k)) = ∑ k ∈ s, (f (c k) : ℂ) • proj (u k) := by
  set M : Matrix ι ι ℂ := ∑ k ∈ s, (c k : ℂ) • proj (u k)
  set N : Matrix ι ι ℂ := ∑ k ∈ s, (f (c k) : ℂ) • proj (u k)
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian (u k)).eq]
  have hPkM : ∀ k ∈ s, proj (u k) * M = (c k : ℂ) • proj (u k) := by
    intro k hk
    simp only [M, Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, proj_mul_proj, hu k hk k hk]; simp [proj]
    · intro l hl hlk
      rw [Matrix.mul_smul, proj_mul_proj, hu k hk l hl]; simp [Ne.symm hlk]
    · intro h; exact absurd hk h
  have hPrestM : (1 - ∑ k ∈ s, proj (u k)) * M = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : ∑ k ∈ s, proj (u k) * M = M := Finset.sum_congr rfl fun k hk => hPkM k hk
    rw [hsum, sub_self]
  let U : Matrix ι ι ℂ := hMH.eigenvectorUnitary
  have hU_mul_star : U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have heig : ∀ j : ι,
      cfc f M *ᵥ (hMH.eigenvectorBasis j).ofLp = N *ᵥ (hMH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hMH.eigenvectorBasis j).ofLp
    set lam : ℝ := hMH.eigenvalues j
    have hv_eig : M *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hMH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f M *ᵥ v = (f lam : ℂ) • v := by
      rw [cfc_spectral_sum hMH f, Matrix.sum_mulVec, Finset.sum_eq_single j]
      · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH j j]; simp [v, lam]
      · intro l _ hlj
        rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH l j]; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcfc_v]
    have hfk : ∀ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v) = (f (c k) : ℂ) • (proj (u k) *ᵥ v) := by
      intro k hk
      by_cases hPv : proj (u k) *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c k : ℂ) • (proj (u k) *ᵥ v) = (lam : ℂ) • (proj (u k) *ᵥ v) := by
          calc (c k : ℂ) • (proj (u k) *ᵥ v)
              = ((c k : ℂ) • proj (u k)) *ᵥ v := by rw [Matrix.smul_mulVec]
            _ = (proj (u k) * M) *ᵥ v := by rw [hPkM k hk]
            _ = proj (u k) *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = proj (u k) *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
            _ = (lam : ℂ) • (proj (u k) *ᵥ v) := by rw [Matrix.mulVec_smul]
        have hsub : ((c k : ℂ) - (lam : ℂ)) • (proj (u k) *ᵥ v) = 0 := by
          rw [sub_smul, hcl, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · rw [Complex.ofReal_injective (sub_eq_zero.mp h)]
        · exact absurd h hPv
    have hfrest : (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
      by_cases hPv : (1 - ∑ k ∈ s, proj (u k)) *ᵥ v = 0
      · simp [hPv]
      · have h0 : (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
          calc (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v)
              = (1 - ∑ k ∈ s, proj (u k)) *ᵥ ((lam : ℂ) • v) := by rw [Matrix.mulVec_smul]
            _ = (1 - ∑ k ∈ s, proj (u k)) *ᵥ (M *ᵥ v) := by rw [hv_eig]
            _ = ((1 - ∑ k ∈ s, proj (u k)) * M) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
            _ = 0 *ᵥ v := by rw [hPrestM]
            _ = 0 := Matrix.zero_mulVec v
        rcases smul_eq_zero.mp h0 with h | h
        · simp [Complex.ofReal_eq_zero.mp h, hf0]
        · exact absurd h hPv
    have hv_decomp : v = (∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, add_sub_cancel]
    calc (f lam : ℂ) • v
        = (f lam : ℂ) • ((∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [← hv_decomp]
      _ = (∑ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v)) +
            (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [smul_add, Finset.smul_sum]
      _ = (∑ k ∈ s, (f (c k) : ℂ) • (proj (u k) *ᵥ v)) + 0 := by
            rw [hfrest, Finset.sum_congr rfl hfk]
      _ = N *ᵥ v := by
            rw [add_zero, Matrix.sum_mulVec]
            refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec]
  have hmul : cfc f M * U = N * U := by
    ext i j
    have hj := congr_fun (heig j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hj
  calc cfc f M = cfc f M * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        rw [hU_mul_star, Matrix.mul_one]
    _ = (cfc f M * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [Matrix.mul_assoc]
    _ = (N * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = N * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [Matrix.mul_assoc]
    _ = N := by rw [hU_mul_star, Matrix.mul_one]

private lemma entropy_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0) :
    entropy (∑ k ∈ s, (c k : ℂ) • proj (u k)) =
      (∑ k ∈ s, Real.negMulLog (c k)) / Real.log 2 := by
  unfold entropy
  rw [cfc_of_orthonormal_expansion s c u hu Real.negMulLog Real.negMulLog_zero]
  rw [Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace =
      ((∑ k ∈ s, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hu k hk k hk]; simp
  rw [htr, Complex.ofReal_re]

private lemma entropy_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : 0 ≤ entropy ρ := by
  have hH := hρ.1.isHermitian
  rw [entropy_eq_sum_eigenvalues hH]
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (le_of_lt (Real.log_pos one_lt_two))
  have hnn : 0 ≤ hH.eigenvalues k := hρ.1.eigenvalues_nonneg k
  have hle1 : hH.eigenvalues k ≤ 1 := by
    have hsum : ∑ j : ι, hH.eigenvalues j = 1 := by
      rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ k)
  exact Real.negMulLog_nonneg hnn hle1

private lemma entropy_le_logb_card {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    entropy ρ ≤ Real.logb 2 (Fintype.card ι) := by
  have hH := hρ.1.isHermitian
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ k : ι, hH.eigenvalues k = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun k : ι => hH.eigenvalues k)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
    (by simp [ne_of_gt hd_pos])
    (fun k _ => hρ.1.eigenvalues_nonneg k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
  have hmul : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) ≤ Real.log (Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen (le_of_lt hd_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul] at h1
    have hrhs : (Fintype.card ι : ℝ) * Real.negMulLog (Fintype.card ι : ℝ)⁻¹ =
        Real.log (Fintype.card ι) := by
      simp only [Real.negMulLog, Real.log_inv]
      field_simp [ne_of_gt hd_pos]
    rwa [hrhs] at h1
  rw [entropy_eq_sum_eigenvalues hH, Real.logb]
  exact div_le_div_of_nonneg_right hmul (le_of_lt (Real.log_pos one_lt_two))

private lemma entropy_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy (Matrix.reindex e e M) = entropy M := by
  let u : ι → κ → ℂ := fun k x => (hM.eigenvectorBasis k).ofLp (e.symm x)
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp := by
      simp only [dotProduct, Pi.star_apply, u]
      exact Equiv.sum_comp e.symm (fun i => star ((hM.eigenvectorBasis k).ofLp i) *
        (hM.eigenvectorBasis l).ofLp i)
    rw [hdot, eigenvector_orthonormal hM k l]
  have hM_eq : Matrix.reindex e e M = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext x y
    have hspec := congr_fun (congr_fun (spectral_sum hM) (e.symm x)) (e.symm y)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, u] using hspec
  rw [hM_eq, entropy_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu,
    entropy_eq_sum_eigenvalues hM]

private lemma entropy_conj_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy (V * M * Vᴴ) = entropy M := by
  let u : ι → κ → ℂ := fun k => V *ᵥ (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis k).ofLp ⬝ᵥ ((Vᴴ * V) *ᵥ (hM.eigenvectorBasis l).ofLp) := by
      simp only [u, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ x : κ, ∑ y : ι, ∑ z : ι,
            star (V x y) * star ((hM.eigenvectorBasis k).ofLp y) *
              (V x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : ι, ∑ x : κ, ∑ z : ι,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (V x y) * V x z * (hM.eigenvectorBasis l).ofLp z) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y : ι, ∑ z : ι, ∑ x : κ,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (V x y) * V x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hdot, hV, Matrix.one_mulVec, eigenvector_orthonormal hM k l]
  have hVM : V * M * Vᴴ = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext x y
    conv_lhs => rw [spectral_sum hM]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      proj, vecMulVec_apply, u, mulVec, dotProduct, smul_eq_mul, star_sum, star_mul',
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ z : ι, ∑ i : ι, ∑ k : ι,
          V x k * ((hM.eigenvalues i : ℂ) * ((hM.eigenvectorBasis i).ofLp k *
            star ((hM.eigenvectorBasis i).ofLp z))) * star (V y z) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ i : ι, ∑ z : ι, ∑ k : ι,
          (hM.eigenvalues i : ℂ) * (V x k * (hM.eigenvectorBasis i).ofLp k *
            (star (V y z) * star ((hM.eigenvectorBasis i).ofLp z))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun k _ => by ring
  rw [hVM, entropy_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu,
    entropy_eq_sum_eigenvalues hM]

private lemma entropy_tensorState {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : IsDensity A) (hB : IsDensity B) :
    entropy (tensorState A B) = entropy A + entropy B := by
  have hAH := hA.1.isHermitian
  have hBH := hB.1.isHermitian
  let u : α × β → α × β → ℂ := fun p q =>
    (hAH.eigenvectorBasis p.1).ofLp q.1 * (hBH.eigenvectorBasis p.2).ofLp q.2
  have hu : ∀ p ∈ (Finset.univ : Finset (α × β)), ∀ q ∈ (Finset.univ : Finset (α × β)),
      star (u p) ⬝ᵥ u q = if p = q then 1 else 0 := by
    intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _
    have hdot : star (u (i₁, j₁)) ⬝ᵥ u (i₂, j₂) =
        (star (hAH.eigenvectorBasis i₁).ofLp ⬝ᵥ (hAH.eigenvectorBasis i₂).ofLp) *
        (star (hBH.eigenvectorBasis j₁).ofLp ⬝ᵥ (hBH.eigenvectorBasis j₂).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, eigenvector_orthonormal hAH i₁ i₂, eigenvector_orthonormal hBH j₁ j₂]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  have hAB : tensorState A B =
      ∑ p : α × β, ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hA1 := congr_fun (congr_fun (spectral_sum hAH) x₁) x₂
    have hB1 := congr_fun (congr_fun (spectral_sum hBH) y₁) y₂
    simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul, smul_eq_mul, u, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hAB, entropy_of_orthonormal_expansion Finset.univ _ u hu, Fintype.sum_prod_type]
  have hmul : ∀ x y : ℝ, Real.negMulLog (x * y) = x * Real.negMulLog y + y * Real.negMulLog x := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp only [Real.negMulLog]; rw [Real.log_mul hx hy]; ring
  simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumA : ∑ i : α, hAH.eigenvalues i = 1 := by
    rw [sum_eigenvalues_eq_trace_re hAH, hA.2]; simp
  have hsumB : ∑ j : β, hBH.eigenvalues j = 1 := by
    rw [sum_eigenvalues_eq_trace_re hBH, hB.2]; simp
  rw [hsumA, hsumB]
  simp only [one_mul, add_div, entropy_eq_sum_eigenvalues hAH, entropy_eq_sum_eigenvalues hBH]
  ring

private lemma ptraceRight_quadForm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) (x : α → ℂ) :
    star x ⬝ᵥ (ptraceRight M *ᵥ x) =
      ∑ k : β, star (fun p : α × β => if p.2 = k then x p.1 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.2 = k then x p.1 else 0)) := by
  have hR : ∀ k : β,
      star (fun p : α × β => if p.2 = k then x p.1 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.2 = k then x p.1 else 0)) =
      ∑ i : α, ∑ j : α, star (x i) * M (i, k) (j, k) * x j := by
    intro k
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [mul_assoc]
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hR]
  simp only [dotProduct, mulVec, ptraceRight, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : α, ∑ j : α, ∑ k : β, star (x i) * (M (i, k) (j, k) * x j)
      = ∑ i : α, ∑ k : β, ∑ j : α, star (x i) * (M (i, k) (j, k) * x j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : β, ∑ i : α, ∑ j : α, star (x i) * M (i, k) (j, k) * x j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring

private lemma ptraceLeft_quadForm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) (x : β → ℂ) :
    star x ⬝ᵥ (ptraceLeft M *ᵥ x) =
      ∑ k : α, star (fun p : α × β => if p.1 = k then x p.2 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.1 = k then x p.2 else 0)) := by
  have hL : ∀ k : α,
      star (fun p : α × β => if p.1 = k then x p.2 else 0) ⬝ᵥ
        (M *ᵥ (fun p : α × β => if p.1 = k then x p.2 else 0)) =
      ∑ i : β, ∑ j : β, star (x i) * M (k, i) (k, j) * x j := by
    intro k
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
      · intro l _ hl; refine Finset.sum_eq_zero fun j _ => by simp [hl]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro l _ hl; refine Finset.sum_eq_zero fun i _ => by simp [hl]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hL]
  simp only [dotProduct, mulVec, ptraceLeft, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : β, ∑ j : β, ∑ k : α, star (x i) * (M (k, i) (k, j) * x j)
      = ∑ i : β, ∑ k : α, ∑ j : β, star (x i) * (M (k, i) (k, j) * x j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : α, ∑ i : β, ∑ j : β, star (x i) * M (k, i) (k, j) * x j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring

private lemma ptraceRight_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) :
    (ptraceRight M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [ptraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congr_fun (congr_fun hM.1.eq (i, k)) (j, k)
    simpa [Matrix.conjTranspose_apply] using this
  · rw [ptraceRight_quadForm]
    exact Finset.sum_nonneg fun k _ => hM.2 _

private lemma ptraceLeft_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) :
    (ptraceLeft M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [ptraceLeft, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congr_fun (congr_fun hM.1.eq (k, i)) (k, j)
    simpa [Matrix.conjTranspose_apply] using this
  · rw [ptraceLeft_quadForm]
    exact Finset.sum_nonneg fun k _ => hM.2 _

private lemma ptraceRight_posDef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosDef) : (ptraceRight M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(ptraceRight_posSemidef hM.posSemidef).isHermitian, fun x hx => ?_⟩
  rw [ptraceRight_quadForm]
  have hne : ∀ k : β, (fun p : α × β => if p.2 = k then x p.1 else 0) ≠ 0 := by
    intro k hk; apply hx; ext a; simpa using congr_fun hk (a, k)
  exact Finset.sum_pos (fun k _ => (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (hne k))
    Finset.univ_nonempty

private lemma ptraceLeft_posDef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty α]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosDef) : (ptraceLeft M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(ptraceLeft_posSemidef hM.posSemidef).isHermitian, fun x hx => ?_⟩
  rw [ptraceLeft_quadForm]
  have hne : ∀ k : α, (fun p : α × β => if p.1 = k then x p.2 else 0) ≠ 0 := by
    intro k hk; apply hx; ext b; simpa using congr_fun hk (k, b)
  exact Finset.sum_pos (fun k _ => (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (hne k))
    Finset.univ_nonempty

private lemma trace_ptraceRight {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceRight M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceRight, Fintype.sum_prod_type]

private lemma trace_ptraceLeft {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceLeft M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceLeft, Fintype.sum_prod_type_right]

private lemma posDef_tensorState {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (tensorState A B).PosDef := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let u : α × β → α × β → ℂ := fun p q =>
    (hAH.eigenvectorBasis p.1).ofLp q.1 * (hBH.eigenvectorBasis p.2).ofLp q.2
  have hAB : tensorState A B =
      ∑ p : α × β, ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hA1 := congr_fun (congr_fun (spectral_sum hAH) a₁) a₂
    have hB1 := congr_fun (congr_fun (spectral_sum hBH) b₁) b₂
    simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul, smul_eq_mul, u, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (tensorState A B)ᴴ = _
    rw [hAB, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian _).eq]
  · have hI : (1 : Matrix (α × β) (α × β) ℂ) = ∑ p : α × β, proj (u p) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have hIA : (1 : Matrix α α ℂ) a₁ a₂ = ∑ i : α, proj (hAH.eigenvectorBasis i).ofLp a₁ a₂ := by
        have hU := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
        simpa [Matrix.mul_apply, proj, vecMulVec_apply, Pi.star_apply, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] using (congr_fun (congr_fun hU a₁) a₂).symm
      have hIB : (1 : Matrix β β ℂ) b₁ b₂ = ∑ j : β, proj (hBH.eigenvectorBasis j).ofLp b₁ b₂ := by
        have hU := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
        simpa [Matrix.mul_apply, proj, vecMulVec_apply, Pi.star_apply, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] using (congr_fun (congr_fun hU b₁) b₂).symm
      have h1 : (1 : Matrix (α × β) (α × β) ℂ) (a₁, b₁) (a₂, b₂) =
          (1 : Matrix α α ℂ) a₁ a₂ * (1 : Matrix β β ℂ) b₁ b₂ := by
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]
      rw [h1, hIA, hIB]
      simp only [Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum, u, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hnorm : star x ⬝ᵥ x = ∑ p : α × β, (Complex.normSq (star (u p) ⬝ᵥ x) : ℂ) := by
      calc star x ⬝ᵥ x = star x ⬝ᵥ ((1 : Matrix (α × β) (α × β) ℂ) *ᵥ x) := by rw [Matrix.one_mulVec]
        _ = ∑ p : α × β, star x ⬝ᵥ (proj (u p) *ᵥ x) := by rw [hI, Matrix.sum_mulVec, dotProduct_sum]
        _ = ∑ p : α × β, (Complex.normSq (star (u p) ⬝ᵥ x) : ℂ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
            have hconj : star x ⬝ᵥ u p = star (star (u p) ⬝ᵥ x) := by
              simp [dotProduct, star_sum, star_mul', mul_comm]
            rw [hconj, Complex.star_def, Complex.mul_conj]
    rcases Function.ne_iff.mp hx with ⟨q, hq⟩
    have hre : 0 < ∑ p : α × β, Complex.normSq (star (u p) ⬝ᵥ x) := by
      have hpos : 0 < (star x ⬝ᵥ x).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_pos' (fun r _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
        · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg _
        · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_pos.mpr hq
      rw [hnorm, ← Complex.ofReal_sum, Complex.ofReal_re] at hpos
      exact hpos
    have hex : ∃ p, 0 < Complex.normSq (star (u p) ⬝ᵥ x) := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) fun p _ => hall p]
    rcases hex with ⟨p₀, hp₀⟩
    rw [hAB, Matrix.sum_mulVec, dotProduct_sum]
    have hval : ∀ p : α × β,
        star x ⬝ᵥ ((((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p)) *ᵥ x) =
        ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 *
          Complex.normSq (star (u p) ⬝ᵥ x) : ℝ) : ℂ) := by
      intro p
      rw [Matrix.smul_mulVec, dotProduct_smul, proj_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hconj : star x ⬝ᵥ u p = star (star (u p) ⬝ᵥ x) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul]
    simp_rw [hval, ← Complex.ofReal_sum]
    rw [Complex.zero_lt_real]
    refine Finset.sum_pos' (fun p _ => mul_nonneg (mul_nonneg (le_of_lt (hA.eigenvalues_pos p.1))
      (le_of_lt (hB.eigenvalues_pos p.2))) (Complex.normSq_nonneg _))
      ⟨p₀, Finset.mem_univ p₀, mul_pos (mul_pos (hA.eigenvalues_pos p₀.1)
        (hB.eigenvalues_pos p₀.2)) hp₀⟩

private lemma cfc_log_tensorState {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log (tensorState A B) =
      tensorState (cfc Real.log A) 1 + tensorState 1 (cfc Real.log B) := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let u : α × β → α × β → ℂ := fun p q =>
    (hAH.eigenvectorBasis p.1).ofLp q.1 * (hBH.eigenvectorBasis p.2).ofLp q.2
  have hu : ∀ p ∈ (Finset.univ : Finset (α × β)), ∀ q ∈ (Finset.univ : Finset (α × β)),
      star (u p) ⬝ᵥ u q = if p = q then 1 else 0 := by
    intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _
    have hdot : star (u (i₁, j₁)) ⬝ᵥ u (i₂, j₂) =
        (star (hAH.eigenvectorBasis i₁).ofLp ⬝ᵥ (hAH.eigenvectorBasis i₂).ofLp) *
        (star (hBH.eigenvectorBasis j₁).ofLp ⬝ᵥ (hBH.eigenvectorBasis j₂).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, eigenvector_orthonormal hAH i₁ i₂, eigenvector_orthonormal hBH j₁ j₂]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  have hAB : tensorState A B =
      ∑ p : α × β, ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hA1 := congr_fun (congr_fun (spectral_sum hAH) a₁) a₂
    have hB1 := congr_fun (congr_fun (spectral_sum hBH) b₁) b₂
    simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul, smul_eq_mul, u, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hAB, cfc_of_orthonormal_expansion Finset.univ
    (fun p => hAH.eigenvalues p.1 * hBH.eigenvalues p.2) u hu Real.log Real.log_zero]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hIA : (1 : Matrix α α ℂ) a₁ a₂ = ∑ i : α, proj (hAH.eigenvectorBasis i).ofLp a₁ a₂ := by
    have hU := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
    simpa [Matrix.mul_apply, proj, vecMulVec_apply, Pi.star_apply, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using (congr_fun (congr_fun hU a₁) a₂).symm
  have hIB : (1 : Matrix β β ℂ) b₁ b₂ = ∑ j : β, proj (hBH.eigenvectorBasis j).ofLp b₁ b₂ := by
    have hU := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
    simpa [Matrix.mul_apply, proj, vecMulVec_apply, Pi.star_apply, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using (congr_fun (congr_fun hU b₁) b₂).symm
  simp only [Matrix.add_apply, tensorState, kroneckerMap_apply,
    cfc_spectral_sum hAH Real.log, cfc_spectral_sum hBH Real.log, hIA, hIB]
  simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, u, star_mul']
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (ne_of_gt (hA.eigenvalues_pos i)) (ne_of_gt (hB.eigenvalues_pos j)),
    Complex.ofReal_add]
  ring

private lemma trace_mul_cfc_log_eq_neg_entropy {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (Matrix.trace (A * cfc Real.log A)).re = -entropy A * Real.log 2 := by
  have hAH := hA.isHermitian
  have htr : (Matrix.trace (A * cfc Real.log A)).re =
      ∑ i : ι, hAH.eigenvalues i * Real.log (hAH.eigenvalues i) := by
    have hprod : A * cfc Real.log A =
        (∑ i : ι, (hAH.eigenvalues i : ℂ) • proj (hAH.eigenvectorBasis i).ofLp) *
        (∑ j : ι, (Real.log (hAH.eigenvalues j) : ℂ) • proj (hAH.eigenvectorBasis j).ofLp) :=
      congrArg₂ (· * ·) (spectral_sum hAH) (cfc_spectral_sum hAH Real.log)
    rw [hprod]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      proj_mul_proj]
    have hinner : ∀ x : ι,
        ∑ i : ι,
          ((Real.log (hAH.eigenvalues x) : ℂ) •
            ((hAH.eigenvalues i : ℂ) •
              ((star (hAH.eigenvectorBasis i).ofLp ⬝ᵥ (hAH.eigenvectorBasis x).ofLp) •
                vecMulVec (hAH.eigenvectorBasis i).ofLp (star (hAH.eigenvectorBasis x).ofLp)))).trace =
        ((hAH.eigenvalues x * Real.log (hAH.eigenvalues x) : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, eigenvector_orthonormal hAH x x,
          if_pos rfl]
        have htrv : (vecMulVec (hAH.eigenvectorBasis x).ofLp
            (star (hAH.eigenvectorBasis x).ofLp)).trace = 1 := by
          have : (vecMulVec (hAH.eigenvectorBasis x).ofLp
              (star (hAH.eigenvectorBasis x).ofLp)).trace =
              star (hAH.eigenvectorBasis x).ofLp ⬝ᵥ (hAH.eigenvectorBasis x).ofLp := by
            simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
          rw [this, eigenvector_orthonormal hAH x x, if_pos rfl]
        rw [htrv]; simp [Complex.ofReal_mul, mul_comm]
      · intro i _ hix
        rw [eigenvector_orthonormal hAH i x, if_neg hix, zero_smul, smul_zero, smul_zero,
          Matrix.trace_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [Finset.sum_congr rfl fun x _ => hinner x, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [htr, entropy_eq_sum_eigenvalues hAH, neg_mul,
    div_mul_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
  simp [Real.negMulLog, Finset.sum_neg_distrib]

private lemma entropy_mix_id {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) {t : ℝ} :
    entropy (((1 - t : ℝ) : ℂ) • ρ + ((t / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1) =
      (∑ k : ι, Real.negMulLog ((1 - t) * hρ.1.isHermitian.eigenvalues k +
        t / (Fintype.card ι : ℝ))) / Real.log 2 := by
  have hH := hρ.1.isHermitian
  have hI : (1 : Matrix ι ι ℂ) = ∑ k : ι, proj (hH.eigenvectorBasis k).ofLp := by
    have hU := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    ext i j
    simpa [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply,
      Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using
      (congr_fun (congr_fun hU i) j).symm
  have hmix : ((1 - t : ℝ) : ℂ) • ρ + ((t / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1 =
      ∑ k : ι, (((1 - t) * hH.eigenvalues k + t / (Fintype.card ι : ℝ) : ℝ) : ℂ) •
        proj (hH.eigenvectorBasis k).ofLp := by
    conv_lhs => rw [spectral_sum hH, hI]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul,
      Complex.ofReal_add, Complex.ofReal_mul]
  rw [hmix, entropy_of_orthonormal_expansion Finset.univ _ _ (fun k _ l _ =>
    eigenvector_orthonormal hH k l)]

private lemma posDef_mix_id {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (((1 - t : ℝ) : ℂ) • ρ + ((t / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1).PosDef :=
  posDef_add_posSemidef (real_smul_posSemidef hρ (by linarith))
    (real_smul_posDef Matrix.PosDef.one (div_pos ht0 (Nat.cast_pos.mpr Fintype.card_pos)))

/-! ## Section 2: Joint convexity of relative entropy and Strong Subadditivity -/

private noncomputable def relEntropy {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (A * cfc Real.log A - A * cfc Real.log B)).re

private noncomputable def varQuad {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ℝ) (A B X : Matrix ι ι ℂ) : ℝ :=
  2 * (Aᴴ * X).trace.re - (Xᴴ * A * X).trace.re - u * (Xᴴ * X * B).trace.re

private noncomputable def lyapVal {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (u : ℝ) : ℝ :=
  let hAH := hA.isHermitian
  let hBH := hB.isHermitian
  let U : Matrix ι ι ℂ := hAH.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hBH.eigenvectorUnitary
  ∑ i : ι, ∑ j : ι,
    Complex.normSq ((Uᴴ * V) i j) *
      (hAH.eigenvalues i ^ 2 / (hAH.eigenvalues i + u * hBH.eigenvalues j))

private lemma trace_posSemidef_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  rw [← sum_eigenvalues_eq_trace_re hM.isHermitian]
  exact Finset.sum_nonneg fun i _ => hM.eigenvalues_nonneg i

private lemma conjTranspose_mul_mul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (Y : Matrix ι ι ℂ) :
    (Yᴴ * A * Y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · change (Yᴴ * A * Y)ᴴ = Yᴴ * A * Y
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.eq, Matrix.mul_assoc]
  · have hdot : star x ⬝ᵥ ((Yᴴ * A * Y) *ᵥ x) = star (Y *ᵥ x) ⬝ᵥ (A *ᵥ (Y *ᵥ x)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
            star (x a) * (star (Y d a) * A d c * Y c b * x b)
          = ∑ d : ι, ∑ c : ι, ∑ a : ι, ∑ b : ι,
            star (Y d a) * star (x a) * (A d c * (Y c b * x b)) := by
            trans ∑ a : ι, ∑ d : ι, ∑ b : ι, ∑ c : ι,
              star (x a) * (star (Y d a) * A d c * Y c b * x b)
            · refine Finset.sum_congr rfl fun a _ => ?_
              trans ∑ b : ι, ∑ d : ι, ∑ c : ι,
                star (x a) * (star (Y d a) * A d c * Y c b * x b)
              · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
              · exact Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            trans ∑ a : ι, ∑ c : ι, ∑ b : ι,
              star (x a) * (star (Y d a) * A d c * Y c b * x b)
            · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ d : ι, ∑ c : ι, ∑ b : ι, ∑ a : ι,
            star (Y d a) * star (x a) * (A d c * (Y c b * x b)) :=
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [hdot]
    exact hA.2 (Y *ᵥ x)

private lemma lyapVal_variational {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {u : ℝ} (hu : 0 < u) :
    (∀ X : Matrix ι ι ℂ, varQuad u A B X ≤ lyapVal hA hB u) ∧
    ∃ X₀ : Matrix ι ι ℂ, varQuad u A B X₀ = lyapVal hA hB u := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let U : Matrix ι ι ℂ := hAH.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hBH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAH.eigenvectorUnitary
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
  have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hBH.eigenvectorUnitary
  let a : ι → ℝ := hAH.eigenvalues
  let b : ι → ℝ := hBH.eigenvalues
  have ha : ∀ i, 0 < a i := fun i => hA.eigenvalues_pos i
  have hb : ∀ j, 0 < b j := fun j => hB.eigenvalues_pos j
  have hden : ∀ i j, a i + u * b j ≠ 0 := fun i j => ne_of_gt (by nlinarith [ha i, hb j])
  have hU_A : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ a) := by
    have hspec : A = U * diagonal (RCLike.ofReal ∘ a) * Uᴴ := by
      simpa [U, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hAH.spectral_theorem
    calc Uᴴ * A * U = Uᴴ * (U * diagonal (RCLike.ofReal ∘ a) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ a) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ a) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  have hV_B : Vᴴ * B * V = diagonal (RCLike.ofReal ∘ b) := by
    have hspec : B = V * diagonal (RCLike.ofReal ∘ b) * Vᴴ := by
      simpa [V, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hBH.spectral_theorem
    calc Vᴴ * B * V = Vᴴ * (V * diagonal (RCLike.ofReal ∘ b) * Vᴴ) * V := by rw [hspec]
      _ = (Vᴴ * V) * diagonal (RCLike.ofReal ∘ b) * (Vᴴ * V) := by simp [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ b) := by rw [hVhV, Matrix.one_mul, Matrix.mul_one]
  have hUAV : ∀ i j, (Uᴴ * A * V) i j = (a i : ℂ) * (Uᴴ * V) i j := by
    intro i j
    have heq : Uᴴ * A * V = (Uᴴ * A * U) * (Uᴴ * V) := by
      calc Uᴴ * A * V = Uᴴ * A * (1 * V) := by rw [Matrix.one_mul]
        _ = Uᴴ * A * ((U * Uᴴ) * V) := by rw [hUU]
        _ = (Uᴴ * A * U) * (Uᴴ * V) := by simp [Matrix.mul_assoc]
    rw [heq, hU_A]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  let D : Matrix ι ι ℂ := fun i j => (Uᴴ * A * V) i j / ((a i + u * b j : ℝ) : ℂ)
  let X₀ : Matrix ι ι ℂ := U * D * Vᴴ
  have hX₀_eq : A * X₀ + (u : ℂ) • (X₀ * B) = A := by
    have hinner : Uᴴ * (A * X₀ + (u : ℂ) • (X₀ * B)) * V = Uᴴ * A * V := by
      have h1 : Uᴴ * (A * X₀) * V = (Uᴴ * A * U) * D := by
        calc Uᴴ * (A * X₀) * V = (Uᴴ * A * U) * D * (Vᴴ * V) := by simp [X₀, Matrix.mul_assoc]
          _ = (Uᴴ * A * U) * D := by rw [hVhV, Matrix.mul_one]
      have h2 : Uᴴ * ((u : ℂ) • (X₀ * B)) * V = (u : ℂ) • (D * (Vᴴ * B * V)) := by
        calc Uᴴ * ((u : ℂ) • (X₀ * B)) * V
            = (u : ℂ) • ((Uᴴ * U) * D * (Vᴴ * B * V)) := by
                simp [X₀, Matrix.mul_assoc]
          _ = (u : ℂ) • (D * (Vᴴ * B * V)) := by rw [hUhU, Matrix.one_mul]
      rw [Matrix.mul_add, Matrix.add_mul, h1, h2, hU_A, hV_B]
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [RCLike.ofReal_eq_complex_ofReal, Function.comp_apply, smul_eq_mul, D]
      have hne : ((a i : ℂ) + (u : ℂ) * (b j : ℂ)) ≠ 0 := by
        have := Complex.ofReal_ne_zero.mpr (hden i j)
        simpa using this
      push_cast
      field_simp [hne]
    calc A * X₀ + (u : ℂ) • (X₀ * B)
        = (U * Uᴴ) * (A * X₀ + (u : ℂ) • (X₀ * B)) * (V * Vᴴ) := by
            rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * (A * X₀ + (u : ℂ) • (X₀ * B)) * V) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Uᴴ * A * V) * Vᴴ := by rw [hinner]
      _ = (U * Uᴴ) * A * (V * Vᴴ) := by simp [Matrix.mul_assoc]
      _ = A := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  have hX₀_eq' : X₀ᴴ * A + (u : ℂ) • (B * X₀ᴴ) = A := by
    have h := congr_arg Matrix.conjTranspose hX₀_eq
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul A X₀,
      Matrix.conjTranspose_mul X₀ B, Complex.star_def, Complex.conj_ofReal, hAH.eq, hBH.eq] at h
    exact h
  have htr_X₀ : (Aᴴ * X₀).trace.re = lyapVal hA hB u := by
    have hcyc : (Aᴴ * X₀).trace = ((Uᴴ * A * V)ᴴ * D).trace := by
      have h1 : (Aᴴ * X₀).trace = (Vᴴ * Aᴴ * U * D).trace := by
        calc (Aᴴ * X₀).trace = (Aᴴ * (U * D) * Vᴴ).trace := by simp [X₀, Matrix.mul_assoc]
          _ = (Vᴴ * (Aᴴ * (U * D))).trace := Matrix.trace_mul_comm _ _
          _ = (Vᴴ * Aᴴ * U * D).trace := by simp [Matrix.mul_assoc]
      have hconj : Vᴴ * Aᴴ * U = (Uᴴ * A * V)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [h1, hconj]
    rw [hcyc]
    have htr_eq : ((Uᴴ * A * V)ᴴ * D).trace =
        ∑ i : ι, ∑ j : ι, star ((Uᴴ * A * V) i j) * D i j := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_apply]
    rw [htr_eq]
    have hterm : ∀ i j : ι,
        star ((Uᴴ * A * V) i j) * D i j =
        ((Complex.normSq ((Uᴴ * V) i j) * (a i ^ 2 / (a i + u * b j)) : ℝ) : ℂ) := by
      intro i j
      simp only [D, hUAV, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hns : (starRingEnd ℂ) ((Uᴴ * V) i j) * (Uᴴ * V) i j =
          (Complex.normSq ((Uᴴ * V) i j) : ℂ) := by rw [mul_comm, Complex.mul_conj]
      calc _ = ((starRingEnd ℂ) ((Uᴴ * V) i j) * (Uᴴ * V) i j) *
              (((a i : ℂ) ^ 2) / ((a i + u * b j : ℝ) : ℂ)) := by ring
        _ = ((Complex.normSq ((Uᴴ * V) i j) * (a i ^ 2 / (a i + u * b j)) : ℝ) : ℂ) := by
              rw [hns]; push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
    rfl
  have htr_conj_re : ∀ M : Matrix ι ι ℂ, Mᴴ.trace.re = M.trace.re := by
    intro M
    simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
  have hvar_eq : ∀ X : Matrix ι ι ℂ,
      varQuad u A B X = (Aᴴ * X₀).trace.re -
        (((X - X₀)ᴴ * A * (X - X₀)).trace.re + u * ((X - X₀)ᴴ * (X - X₀) * B).trace.re) := by
    intro X
    set Y := X - X₀
    have hY1 : (Yᴴ * A * Y).trace = (Xᴴ * A * X).trace - (Xᴴ * A * X₀).trace -
        (X₀ᴴ * A * X).trace + (X₀ᴴ * A * X₀).trace := by
      simp only [Y, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      ring
    have hY2 : (Yᴴ * Y * B).trace = (Xᴴ * X * B).trace - (Xᴴ * X₀ * B).trace -
        (X₀ᴴ * X * B).trace + (X₀ᴴ * X₀ * B).trace := by
      simp only [Y, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      ring
    have h1 : (Xᴴ * A * X₀).trace + (u : ℂ) * (Xᴴ * X₀ * B).trace = (Xᴴ * A).trace := by
      have : Xᴴ * A * X₀ + (u : ℂ) • (Xᴴ * X₀ * B) = Xᴴ * (A * X₀ + (u : ℂ) • (X₀ * B)) := by
        simp [Matrix.mul_add, Matrix.mul_assoc]
      calc (Xᴴ * A * X₀).trace + (u : ℂ) * (Xᴴ * X₀ * B).trace
          = (Xᴴ * A * X₀ + (u : ℂ) • (Xᴴ * X₀ * B)).trace := by
            rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (Xᴴ * A).trace := by rw [this, hX₀_eq]
    have h2 : (X₀ᴴ * A * X).trace + (u : ℂ) * (X₀ᴴ * X * B).trace = (A * X).trace := by
      have hcyc : (X₀ᴴ * X * B).trace = (B * X₀ᴴ * X).trace := by
        calc (X₀ᴴ * X * B).trace = (B * (X₀ᴴ * X)).trace := Matrix.trace_mul_comm _ _
          _ = (B * X₀ᴴ * X).trace := by rw [Matrix.mul_assoc]
      have : X₀ᴴ * A * X + (u : ℂ) • (B * X₀ᴴ * X) = (X₀ᴴ * A + (u : ℂ) • (B * X₀ᴴ)) * X := by
        simp [Matrix.add_mul, Matrix.mul_assoc]
      calc (X₀ᴴ * A * X).trace + (u : ℂ) * (X₀ᴴ * X * B).trace
          = (X₀ᴴ * A * X + (u : ℂ) • (B * X₀ᴴ * X)).trace := by
            rw [hcyc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (A * X).trace := by rw [this, hX₀_eq']
    have h3 : (X₀ᴴ * A * X₀).trace + (u : ℂ) * (X₀ᴴ * X₀ * B).trace = (X₀ᴴ * A).trace := by
      have : X₀ᴴ * A * X₀ + (u : ℂ) • (X₀ᴴ * X₀ * B) = X₀ᴴ * (A * X₀ + (u : ℂ) • (X₀ * B)) := by
        simp [Matrix.mul_add, Matrix.mul_assoc]
      calc (X₀ᴴ * A * X₀).trace + (u : ℂ) * (X₀ᴴ * X₀ * B).trace
          = (X₀ᴴ * A * X₀ + (u : ℂ) • (X₀ᴴ * X₀ * B)).trace := by
            rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (X₀ᴴ * A).trace := by rw [this, hX₀_eq]
    have hcomb : (Yᴴ * A * Y).trace + (u : ℂ) * (Yᴴ * Y * B).trace =
        (Xᴴ * A * X).trace + (u : ℂ) * (Xᴴ * X * B).trace -
          (Xᴴ * A).trace - (A * X).trace + (X₀ᴴ * A).trace := by
      linear_combination hY1 + (u : ℂ) * hY2 - h1 - h2 + h3
    have hre := congr_arg Complex.re hcomb
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hXA : (Xᴴ * A).trace.re = (Aᴴ * X).trace.re := by
      rw [← htr_conj_re (Aᴴ * X), Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hAX : (A * X).trace.re = (Aᴴ * X).trace.re := by rw [hAH.eq]
    have hX₀A : (X₀ᴴ * A).trace.re = (Aᴴ * X₀).trace.re := by
      rw [← htr_conj_re (Aᴴ * X₀), Matrix.conjTranspose_mul Aᴴ X₀, Matrix.conjTranspose_conjTranspose]
    unfold varQuad
    linarith
  refine ⟨fun X => ?_, X₀, ?_⟩
  · rw [hvar_eq X, htr_X₀]
    set Y := X - X₀
    have h1 : 0 ≤ (Yᴴ * A * Y).trace.re :=
      trace_posSemidef_re_nonneg (conjTranspose_mul_mul_posSemidef hA.posSemidef Y)
    have h2 : 0 ≤ (Yᴴ * Y * B).trace.re := by
      have hcyc : (Yᴴ * Y * B).trace = ((Yᴴ)ᴴ * B * Yᴴ).trace := by
        rw [Matrix.conjTranspose_conjTranspose]
        calc (Yᴴ * Y * B).trace = (Yᴴ * (Y * B)).trace := by rw [Matrix.mul_assoc]
          _ = (Y * B * Yᴴ).trace := Matrix.trace_mul_comm _ _
      rw [hcyc]
      exact trace_posSemidef_re_nonneg (conjTranspose_mul_mul_posSemidef hB.posSemidef Yᴴ)
    nlinarith
  · rw [hvar_eq X₀, htr_X₀, sub_self]; simp

private lemma lyapVal_joint_convex {ι : Type} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℝ} (hu : 0 < u) :
    let hA : (((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂)).PosDef :=
      posDef_add_posSemidef (real_smul_posDef hA₁ ht0).posSemidef
        (real_smul_posDef hA₂ (by linarith))
    let hB : (((t : ℂ) • B₁ + ((1 - t : ℝ) : ℂ) • B₂)).PosDef :=
      posDef_add_posSemidef (real_smul_posDef hB₁ ht0).posSemidef
        (real_smul_posDef hB₂ (by linarith))
    lyapVal hA hB u ≤ t * lyapVal hA₁ hB₁ u + (1 - t) * lyapVal hA₂ hB₂ u := by
  intro hA hB
  obtain ⟨_, X₀, hX₀⟩ := lyapVal_variational hA hB hu
  have hle1 := (lyapVal_variational hA₁ hB₁ hu).1 X₀
  have hle2 := (lyapVal_variational hA₂ hB₂ hu).1 X₀
  have hlin : varQuad u ((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂)
      ((t : ℂ) • B₁ + ((1 - t : ℝ) : ℂ) • B₂) X₀ =
      t * varQuad u A₁ B₁ X₀ + (1 - t) * varQuad u A₂ B₂ X₀ := by
    unfold varQuad
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [← hX₀, hlin]
  nlinarith

private lemma relEntropy_eigen_formula {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    let hAH := hA.isHermitian
    let hBH := hB.isHermitian
    let U : Matrix ι ι ℂ := hAH.eigenvectorUnitary
    let V : Matrix ι ι ℂ := hBH.eigenvectorUnitary
    relEntropy A B = ∑ i : ι, ∑ j : ι,
      Complex.normSq ((Uᴴ * V) i j) *
        (hAH.eigenvalues i * Real.log (hAH.eigenvalues i / hBH.eigenvalues j)) := by
  intro hAH hBH U V
  have hUV : ∀ i j : ι, (Uᴴ * V) i j =
      star (hAH.eigenvectorBasis i).ofLp ⬝ᵥ (hBH.eigenvectorBasis j).ofLp := by
    intro i j
    simp [U, V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hp_row : ∀ i : ι, ∑ j : ι, Complex.normSq ((Uᴴ * V) i j) = 1 := by
    intro i
    have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
    have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAH.eigenvectorUnitary
    have hI : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hVV, Matrix.mul_one]
        _ = 1 := hUhU
    have hii := congr_arg Complex.re (congr_fun (congr_fun hI i) i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hii
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have htrAA : (Matrix.trace (A * cfc Real.log A)).re =
      ∑ i : ι, hAH.eigenvalues i * Real.log (hAH.eigenvalues i) := by
    rw [trace_mul_cfc_log_eq_neg_entropy hA, entropy_eq_sum_eigenvalues hAH, neg_mul,
      div_mul_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
    simp [Real.negMulLog, Finset.sum_neg_distrib]
  have htrAB : (Matrix.trace (A * cfc Real.log B)).re =
      ∑ i : ι, ∑ j : ι, Complex.normSq ((Uᴴ * V) i j) *
        (hAH.eigenvalues i * Real.log (hBH.eigenvalues j)) := by
    have hprod : A * cfc Real.log B =
        (∑ i : ι, (hAH.eigenvalues i : ℂ) • proj (hAH.eigenvectorBasis i).ofLp) *
        (∑ j : ι, (Real.log (hBH.eigenvalues j) : ℂ) • proj (hBH.eigenvectorBasis j).ofLp) :=
      congrArg₂ (· * ·) (spectral_sum hAH) (cfc_spectral_sum hBH Real.log)
    rw [hprod]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul]
    have htrv : (vecMulVec (hAH.eigenvectorBasis i).ofLp
        (star (hBH.eigenvectorBasis j).ofLp)).trace =
        star (hBH.eigenvectorBasis j).ofLp ⬝ᵥ (hAH.eigenvectorBasis i).ofLp := by
      simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
    rw [htrv]
    have hconj : star (hBH.eigenvectorBasis j).ofLp ⬝ᵥ (hAH.eigenvectorBasis i).ofLp =
        star ((Uᴴ * V) i j) := by
      rw [hUV i j]; simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [← hUV i j, hconj, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  unfold relEntropy
  rw [Matrix.trace_sub, Complex.sub_re, htrAA, htrAB]
  have h1 : ∑ i : ι, hAH.eigenvalues i * Real.log (hAH.eigenvalues i) =
      ∑ i : ι, ∑ j : ι, Complex.normSq ((Uᴴ * V) i j) *
        (hAH.eigenvalues i * Real.log (hAH.eigenvalues i)) := by
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hp_row i, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (ne_of_gt (hA.eigenvalues_pos i)) (ne_of_gt (hB.eigenvalues_pos j))]
  ring

private lemma relEntropy_tendsto_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun n : ℕ =>
      ∫ u in ((n : ℝ) + 2)⁻¹..((n : ℝ) + 2),
        (A.trace.re / (1 + u) - A.trace.re / u + lyapVal hA hB u / u))
      atTop (𝓝 (relEntropy A B)) := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let U : Matrix ι ι ℂ := hAH.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hBH.eigenvectorUnitary
  let a : ι → ℝ := hAH.eigenvalues
  let b : ι → ℝ := hBH.eigenvalues
  let p : ι → ι → ℝ := fun i j => Complex.normSq ((Uᴴ * V) i j)
  have hp_row : ∀ i : ι, ∑ j : ι, p i j = 1 := by
    intro i
    have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
    have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAH.eigenvectorUnitary
    have hI : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hVV, Matrix.mul_one]
        _ = 1 := hUhU
    have hii := congr_arg Complex.re (congr_fun (congr_fun hI i) i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hii
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have htrA : A.trace.re = ∑ i : ι, ∑ j : ι, p i j * a i := by
    rw [← sum_eigenvalues_eq_trace_re hAH]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hp_row i, one_mul]
  have hint_eq : ∀ n : ℕ,
      (∫ u in ((n : ℝ) + 2)⁻¹..((n : ℝ) + 2),
        (A.trace.re / (1 + u) - A.trace.re / u + lyapVal hA hB u / u)) =
      ∑ i : ι, ∑ j : ι, p i j * a i *
        (Real.log ((1 + ((n : ℝ) + 2)) / (a i / b j + ((n : ℝ) + 2))) +
         Real.log ((a i / b j + ((n : ℝ) + 2)⁻¹) / (1 + ((n : ℝ) + 2)⁻¹))) := by
    intro n
    set ε : ℝ := ((n : ℝ) + 2)⁻¹
    set R : ℝ := (n : ℝ) + 2
    have hε : 0 < ε := inv_pos.mpr (by positivity)
    have hεR : ε ≤ R := by
      have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ hR1
      linarith
    have hcongr : Set.EqOn
        (fun u => A.trace.re / (1 + u) - A.trace.re / u + lyapVal hA hB u / u)
        (fun u => ∑ i : ι, ∑ j : ι,
          p i j * a i * (1 / (1 + u) - 1 / (a i / b j + u)))
        (Set.uIcc ε R) := by
      intro u hu
      rw [Set.uIcc_of_le hεR] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hε hu.1
      rw [htrA]
      simp only [lyapVal, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hai : 0 < a i := hA.eigenvalues_pos i
      have hbj : 0 < b j := hB.eigenvalues_pos j
      have h1 : 1 + u ≠ 0 := by linarith
      have h2 : a i + u * b j ≠ 0 := by nlinarith
      have h3 : a i / b j + u ≠ 0 := by positivity
      change p i j * a i / (1 + u) - p i j * a i / u +
          p i j * (a i ^ 2 / (a i + u * b j)) / u =
        p i j * a i * (1 / (1 + u) - 1 / (a i / b j + u))
      field_simp [ne_of_gt hu0, ne_of_gt hbj, h1, h2, h3]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hterm_cont : ∀ i j : ι,
        ContinuousOn (fun u => p i j * a i * (1 / (1 + u) - 1 / (a i / b j + u)))
          (Set.uIcc ε R) := by
      intro i j
      rw [Set.uIcc_of_le hεR]
      refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => ?_
        linarith [hu.1]
      · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => ?_
        have hpos : 0 < a i / b j := div_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
        linarith [hu.1]
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i u => ∑ j : ι, p i j * a i * (1 / (1 + u) - 1 / (a i / b j + u)))
      (fun i _ => (continuousOn_finsetSum _ fun j _ => hterm_cont i j).intervalIntegrable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun j u => p i j * a i * (1 / (1 + u) - 1 / (a i / b j + u)))
      (fun j _ => (hterm_cont i j).intervalIntegrable)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    set x : ℝ := a i / b j
    have hx : 0 < x := div_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
    let F : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (x + u)
    have hderiv : ∀ u ∈ Set.uIcc ε R, HasDerivAt F (1 / (1 + u) - 1 / (x + u)) u := by
      intro u hu
      rw [Set.uIcc_of_le hεR] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hε hu.1
      have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + u)) u := by
        simpa [one_div] using ((hasDerivAt_id u).const_add (1 : ℝ)).log (by dsimp only [id_eq]; linarith)
      have h2 : HasDerivAt (fun u => Real.log (x + u)) (1 / (x + u)) u := by
        simpa [one_div] using ((hasDerivAt_id u).const_add x).log (by dsimp only [id_eq]; linarith)
      exact h1.sub h2
    have hint : IntervalIntegrable (fun u => 1 / (1 + u) - 1 / (x + u)) MeasureTheory.volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεR]
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  simp_rw [hint_eq]
  rw [relEntropy_eigen_formula hA hB]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hx : 0 < a i / b j := div_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
  set x : ℝ := a i / b j
  have ht_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim1 : Tendsto (fun n : ℕ => Real.log ((1 + ((n : ℝ) + 2)) / (x + ((n : ℝ) + 2))))
      atTop (𝓝 0) := by
    have hfrac : Tendsto (fun n : ℕ => (1 + ((n : ℝ) + 2)) / (x + ((n : ℝ) + 2))) atTop (𝓝 1) := by
      have heq : ∀ n : ℕ, (1 + ((n : ℝ) + 2)) / (x + ((n : ℝ) + 2)) =
          (((n : ℝ) + 2)⁻¹ + 1) / (x * ((n : ℝ) + 2)⁻¹ + 1) := by
        intro n
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp [ne_of_gt hpos]
      simp_rw [heq]
      have hnum : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
        ht_inv.add tendsto_const_nhds
      have hden : Tendsto (fun n : ℕ => x * ((n : ℝ) + 2)⁻¹ + 1) atTop (𝓝 (x * 0 + 1)) :=
        (tendsto_const_nhds.mul ht_inv).add tendsto_const_nhds
      have hdiv := hnum.div hden (by norm_num)
      simp only [zero_add, mul_zero, div_one] at hdiv
      exact hdiv
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hfrac
    simp only [Real.log_one] at hlog
    exact hlog
  have hlim2 : Tendsto (fun n : ℕ => Real.log ((x + ((n : ℝ) + 2)⁻¹) / (1 + ((n : ℝ) + 2)⁻¹)))
      atTop (𝓝 (Real.log x)) := by
    have hfrac : Tendsto (fun n : ℕ => (x + ((n : ℝ) + 2)⁻¹) / (1 + ((n : ℝ) + 2)⁻¹)) atTop (𝓝 x) := by
      have hnum : Tendsto (fun n : ℕ => x + ((n : ℝ) + 2)⁻¹) atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add ht_inv
      have hden : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add ht_inv
      have hdiv := hnum.div hden (by norm_num)
      simp only [add_zero, div_one] at hdiv
      exact hdiv
    exact (Real.continuousAt_log (ne_of_gt hx)).tendsto.comp hfrac
  have hsum_lim := hlim1.add hlim2
  rw [zero_add] at hsum_lim
  have := tendsto_const_nhds (x := p i j * a i) |>.mul hsum_lim
  simpa [mul_assoc] using this

private lemma relEntropy_joint_convex {ι : Type} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    relEntropy ((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂) ((t : ℂ) • B₁ + ((1 - t : ℝ) : ℂ) • B₂) ≤
      t * relEntropy A₁ B₁ + (1 - t) * relEntropy A₂ B₂ := by
  by_cases ht0' : t = 0
  · subst ht0'; simp
  by_cases ht1' : t = 1
  · subst ht1'; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht1'
  have hA : ((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂).PosDef :=
    posDef_add_posSemidef (real_smul_posDef hA₁ ht_pos).posSemidef
      (real_smul_posDef hA₂ (by linarith))
  have hB : ((t : ℂ) • B₁ + ((1 - t : ℝ) : ℂ) • B₂).PosDef :=
    posDef_add_posSemidef (real_smul_posDef hB₁ ht_pos).posSemidef
      (real_smul_posDef hB₂ (by linarith))
  have hlimL := relEntropy_tendsto_integral hA hB
  have hlimR := (tendsto_const_nhds (x := t) |>.mul (relEntropy_tendsto_integral hA₁ hB₁)).add
    (tendsto_const_nhds (x := 1 - t) |>.mul (relEntropy_tendsto_integral hA₂ hB₂))
  refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun n => ?_)
  set ε : ℝ := ((n : ℝ) + 2)⁻¹
  set R : ℝ := (n : ℝ) + 2
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hεR : ε ≤ R := by
    have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [inv_le_one_of_one_le₀ hR1]
  have hint_pos : ∀ {M N : Matrix ι ι ℂ} (hM : M.PosDef) (hN : N.PosDef),
      IntervalIntegrable (fun u => M.trace.re / (1 + u) - M.trace.re / u + lyapVal hM hN u / u)
        MeasureTheory.volume ε R := by
    intro M N hM hN
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hεR]
    refine ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => by
        dsimp only [Pi.add_apply, id_eq]; linarith [hu.1]).sub
      (continuousOn_const.div continuousOn_id fun u hu => by
        dsimp only [id_eq]; linarith [hu.1])).add ?_
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => by
      linarith [hu.1]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun u hu => ?_)
    have hu0 : 0 < u := lt_of_lt_of_le hε hu.1
    exact ne_of_gt (by nlinarith [hM.eigenvalues_pos i, hN.eigenvalues_pos j])
  change (∫ u in ε..R,
      (((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂).trace.re / (1 + u) -
        ((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂).trace.re / u + lyapVal hA hB u / u)) ≤
    t * (∫ u in ε..R, (A₁.trace.re / (1 + u) - A₁.trace.re / u + lyapVal hA₁ hB₁ u / u)) +
    (1 - t) * (∫ u in ε..R, (A₂.trace.re / (1 + u) - A₂.trace.re / u + lyapVal hA₂ hB₂ u / u))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hint_pos hA₁ hB₁).const_mul t) ((hint_pos hA₂ hB₂).const_mul (1 - t))]
  refine intervalIntegral.integral_mono_on hεR (hint_pos hA hB)
    (((hint_pos hA₁ hB₁).const_mul t).add ((hint_pos hA₂ hB₂).const_mul (1 - t))) ?_
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le hε hu.1
  have hconv := lyapVal_joint_convex hA₁ hA₂ hB₁ hB₂ ht_pos ht_lt hu0
  have htr : (((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂)).trace.re =
      t * A₁.trace.re + (1 - t) * A₂.trace.re := by
    simp [Matrix.trace_add, Matrix.trace_smul]
  rw [htr]
  have hdiv : lyapVal hA hB u / u ≤ (t * lyapVal hA₁ hB₁ u + (1 - t) * lyapVal hA₂ hB₂ u) / u :=
    div_le_div_of_nonneg_right hconv (le_of_lt hu0)
  linarith [show (t * A₁.trace.re + (1 - t) * A₂.trace.re) / (1 + u) =
      t * (A₁.trace.re / (1 + u)) + (1 - t) * (A₂.trace.re / (1 + u)) by ring,
    show (t * A₁.trace.re + (1 - t) * A₂.trace.re) / u =
      t * (A₁.trace.re / u) + (1 - t) * (A₂.trace.re / u) by ring,
    show (t * lyapVal hA₁ hB₁ u + (1 - t) * lyapVal hA₂ hB₂ u) / u =
      t * (lyapVal hA₁ hB₁ u / u) + (1 - t) * (lyapVal hA₂ hB₂ u / u) by ring]

private lemma relEntropy_finset_convex {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (w : κ → ℝ) (A B : κ → Matrix ι ι ℂ)
    (hw : ∀ k ∈ s, 0 < w k) (hsum : ∑ k ∈ s, w k = 1)
    (hA : ∀ k ∈ s, (A k).PosDef) (hB : ∀ k ∈ s, (B k).PosDef) :
    relEntropy (∑ k ∈ s, (w k : ℂ) • A k) (∑ k ∈ s, (w k : ℂ) • B k) ≤
      ∑ k ∈ s, w k * relEntropy (A k) (B k) := by
  induction s using Finset.induction generalizing w with
  | empty => simp at hsum
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat] at hsum ⊢
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    by_cases ht : t = ∅
    · subst ht
      simp only [Finset.sum_empty, add_zero] at hsum ⊢
      rw [hsum]; simp
    · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      have hwa : 0 < w a := hw a (Finset.mem_insert_self a t)
      have hrem : 0 < ∑ k ∈ t, w k :=
        Finset.sum_pos (fun k hk => hw k (Finset.mem_insert_of_mem hk)) ht_ne
      have hrem_eq : ∑ k ∈ t, w k = 1 - w a := by linarith
      let w' : κ → ℝ := fun k => w k / (1 - w a)
      have hw'_pos : ∀ k ∈ t, 0 < w' k := fun k hk =>
        div_pos (hw k (Finset.mem_insert_of_mem hk)) (by linarith)
      have hw'_sum : ∑ k ∈ t, w' k = 1 := by
        rw [show ∑ k ∈ t, w' k = (∑ k ∈ t, w k) / (1 - w a) from (Finset.sum_div _ _ _).symm,
          hrem_eq, div_self (by linarith)]
      have hAt_pd : (∑ k ∈ t, (w' k : ℂ) • A k).PosDef := by
        rcases ht_ne with ⟨k₀, hk₀⟩
        rw [← Finset.add_sum_erase _ _ hk₀]
        refine posDef_add_posSemidef ?_ (real_smul_posDef (hA k₀ (Finset.mem_insert_of_mem hk₀)) (hw'_pos k₀ hk₀)) |> fun h => by
          rw [add_comm]; exact h
        exact posSemidef_sum _ _ fun k hk =>
          (real_smul_posDef (hA k (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hk)))
            (hw'_pos k (Finset.mem_of_mem_erase hk))).posSemidef
      have hBt_pd : (∑ k ∈ t, (w' k : ℂ) • B k).PosDef := by
        rcases ht_ne with ⟨k₀, hk₀⟩
        rw [← Finset.add_sum_erase _ _ hk₀]
        refine posDef_add_posSemidef ?_ (real_smul_posDef (hB k₀ (Finset.mem_insert_of_mem hk₀)) (hw'_pos k₀ hk₀)) |> fun h => by
          rw [add_comm]; exact h
        exact posSemidef_sum _ _ fun k hk =>
          (real_smul_posDef (hB k (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hk)))
            (hw'_pos k (Finset.mem_of_mem_erase hk))).posSemidef
      have hsumA_eq : ∑ k ∈ t, (w k : ℂ) • A k =
          ((1 - w a : ℝ) : ℂ) • ∑ k ∈ t, (w' k : ℂ) • A k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, ← Complex.ofReal_mul]
        congr 2; simp only [w']; field_simp [show 1 - w a ≠ 0 by linarith]
      have hsumB_eq : ∑ k ∈ t, (w k : ℂ) • B k =
          ((1 - w a : ℝ) : ℂ) • ∑ k ∈ t, (w' k : ℂ) • B k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, ← Complex.ofReal_mul]
        congr 2; simp only [w']; field_simp [show 1 - w a ≠ 0 by linarith]
      rw [hsumA_eq, hsumB_eq]
      have hstep := relEntropy_joint_convex (hA a (Finset.mem_insert_self a t)) hAt_pd
        (hB a (Finset.mem_insert_self a t)) hBt_pd (le_of_lt hwa) (by linarith)
      have hih := ih w' hw'_pos hw'_sum
        (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => hB k (Finset.mem_insert_of_mem hk))
      have hrhs : (1 - w a) * ∑ k ∈ t, w' k * relEntropy (A k) (B k) =
          ∑ k ∈ t, w k * relEntropy (A k) (B k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [w']; field_simp [show 1 - w a ≠ 0 by linarith]
      nlinarith

private lemma cfc_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (_hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (U * M * Uᴴ) = U * cfc f M * Uᴴ := by
  let u : ι → ι → ℂ := fun k => U *ᵥ (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis k).ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ (hM.eigenvectorBasis l).ofLp) := by
      simp only [u, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ x : ι, ∑ y : ι, ∑ z : ι,
            star (U x y) * star ((hM.eigenvectorBasis k).ofLp y) *
              (U x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : ι, ∑ x : ι, ∑ z : ι,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (U x y) * U x z * (hM.eigenvectorBasis l).ofLp z) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y : ι, ∑ z : ι, ∑ x : ι,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (U x y) * U x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hdot, hUhU, Matrix.one_mulVec, eigenvector_orthonormal hM k l]
  have hconj_eq : ∀ g : ι → ℝ,
      U * (∑ k : ι, (g k : ℂ) • proj (hM.eigenvectorBasis k).ofLp) * Uᴴ =
      ∑ k : ι, (g k : ℂ) • proj (u k) := by
    intro g
    ext x y
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      proj, vecMulVec_apply, u, mulVec, dotProduct, smul_eq_mul, star_sum, star_mul',
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun k _ => by ring
  conv_lhs => rw [spectral_sum hM, hconj_eq]
  rw [cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu f hf0,
    cfc_spectral_sum hM f, hconj_eq]

private lemma posDef_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : (U * A * Uᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.isHermitian.eq, Matrix.mul_assoc]
  · have hU_ne : Uᴴ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc x = (1 : Matrix ι ι ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (U * Uᴴ) *ᵥ x := by rw [hUU]
        _ = U *ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ ((U * A * Uᴴ) *ᵥ x) = star (Uᴴ *ᵥ x) ⬝ᵥ (A *ᵥ (Uᴴ *ᵥ x)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
            star (x a) * (U a d * A d c * star (U b c) * x b)
          = ∑ a : ι, ∑ d : ι, ∑ b : ι, ∑ c : ι,
            star (x a) * (U a d * A d c * star (U b c) * x b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            trans ∑ b : ι, ∑ d : ι, ∑ c : ι,
              star (x a) * (U a d * A d c * star (U b c) * x b)
            · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ d : ι, ∑ c : ι, ∑ b : ι, ∑ a : ι,
            U a d * star (x a) * (A d c * (star (U b c) * x b)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            trans ∑ a : ι, ∑ c : ι, ∑ b : ι,
              star (x a) * (U a d * A d c * star (U b c) * x b)
            · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hU_ne

private lemma relEntropy_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEntropy (U * A * Uᴴ) (U * B * Uᴴ) = relEntropy A B := by
  unfold relEntropy
  rw [cfc_conj_unitary U hUU hUhU hA.isHermitian Real.log Real.log_zero,
    cfc_conj_unitary U hUU hUhU hB.isHermitian Real.log Real.log_zero]
  have h1 : (U * A * Uᴴ) * (U * cfc Real.log A * Uᴴ) = U * (A * cfc Real.log A) * Uᴴ := by
    calc (U * A * Uᴴ) * (U * cfc Real.log A * Uᴴ)
        = U * A * (Uᴴ * U) * cfc Real.log A * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (A * cfc Real.log A) * Uᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
  have h2 : (U * A * Uᴴ) * (U * cfc Real.log B * Uᴴ) = U * (A * cfc Real.log B) * Uᴴ := by
    calc (U * A * Uᴴ) * (U * cfc Real.log B * Uᴴ)
        = U * A * (Uᴴ * U) * cfc Real.log B * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (A * cfc Real.log B) * Uᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hcyc : (U * (A * cfc Real.log A - A * cfc Real.log B) * Uᴴ).trace =
      (A * cfc Real.log A - A * cfc Real.log B).trace := by
    calc (U * (A * cfc Real.log A - A * cfc Real.log B) * Uᴴ).trace
        = (Uᴴ * (U * (A * cfc Real.log A - A * cfc Real.log B))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (A * cfc Real.log A - A * cfc Real.log B)).trace := by rw [Matrix.mul_assoc]
      _ = (A * cfc Real.log A - A * cfc Real.log B).trace := by rw [hUhU, Matrix.one_mul]
  rw [hcyc]

private noncomputable def phase (d : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))

private lemma phase_zero (d : ℕ) : phase d 0 = 1 := by simp [phase]

private lemma phase_add (d : ℕ) (k l : ℤ) : phase d k * phase d l = phase d (k + l) := by
  simp only [phase, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma star_phase (d : ℕ) (k : ℤ) : star (phase d k) = phase d (-k) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private lemma phase_sum_fin {d : ℕ} [NeZero d] (i₁ i₂ : Fin d) :
    ∑ s : Fin d, phase d ((s.val : ℤ) * ((i₁.val : ℤ) - (i₂.val : ℤ))) =
      if i₁ = i₂ then (d : ℂ) else 0 := by
  by_cases h : i₁ = i₂
  · subst h; simp [phase_zero]
  · rw [if_neg h]
    let ζ : ℂ := phase d ((i₁.val : ℤ) - (i₂.val : ℤ))
    have hpow : ∀ s : Fin d, phase d ((s.val : ℤ) * ((i₁.val : ℤ) - (i₂.val : ℤ))) = ζ ^ s.val := by
      intro s
      simp only [ζ, phase, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    have hsum_range : ∑ s : Fin d, ζ ^ s.val = ∑ k ∈ Finset.range d, ζ ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d
    rw [hsum_range]
    have hζd : ζ ^ d = 1 := by
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      simp only [ζ, phase, ← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((i₁.val : ℤ) - (i₂.val : ℤ)) / (d : ℂ)) =
          (((i₁.val : ℤ) - (i₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hd0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp _ from rfl, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have heq : (((i₁.val : ℤ) - (i₂.val : ℤ) : ℤ) : ℂ) = (n : ℂ) * (d : ℂ) := by
        have h' : (2 * Real.pi * Complex.I) * (((i₁.val : ℤ) - (i₂.val : ℤ) : ℤ) : ℂ) =
            (2 * Real.pi * Complex.I) * ((n : ℂ) * (d : ℂ)) := by
          have := congr_arg (· * (d : ℂ)) hn
          simp only [div_mul_cancel₀ _ hd0] at this
          linear_combination this
        exact mul_left_cancel₀ hpi h'
      have hint : (i₁.val : ℤ) - (i₂.val : ℤ) = n * (d : ℤ) := by
        exact_mod_cast heq
      have hlt1 : (i₁.val : ℤ) < d := Int.ofNat_lt.mpr i₁.isLt
      have hlt2 : (i₂.val : ℤ) < d := Int.ofNat_lt.mpr i₂.isLt
      have hne_z : (i₁.val : ℤ) - (i₂.val : ℤ) ≠ 0 := by
        intro h0; exact h (Fin.ext (by omega))
      have hn0 : n ≠ 0 := by intro h0; rw [h0, zero_mul] at hint; exact hne_z hint
      rcases Int.lt_or_gt_of_ne hn0 with hlt | hgt
      · have : n ≤ -1 := by omega
        nlinarith [Int.natCast_nonneg i₁.val, Int.natCast_nonneg i₂.val]
      · have : 1 ≤ n := by omega
        nlinarith [Int.natCast_nonneg i₁.val, Int.natCast_nonneg i₂.val]
    have hgeom : (ζ - 1) * ∑ k ∈ Finset.range d, ζ ^ k = ζ ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private noncomputable def weylUnitary {d : ℕ} [NeZero d] (r s : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if j = i + r then phase d ((s.val : ℤ) * (i.val : ℤ)) else 0

private lemma weylUnitary_mul_star {d : ℕ} [NeZero d] (r s : Fin d) :
    weylUnitary r s * (weylUnitary r s)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylUnitary, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + r)]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_phase, phase_add, add_neg_cancel, phase_zero]
    · have hne : i + r ≠ j + r := fun h => hij (add_right_cancel h)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma weylUnitary_star_mul {d : ℕ} [NeZero d] (r s : Fin d) :
    (weylUnitary r s)ᴴ * weylUnitary r s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylUnitary, Matrix.one_apply]
  rw [Finset.sum_eq_single (i - r)]
  · have h1 : i = i - r + r := (sub_add_cancel i r).symm
    by_cases hij : i = j
    · subst hij
      rw [if_pos h1, if_pos rfl, star_phase, phase_add, neg_add_cancel, phase_zero]
    · have h2 : j ≠ i - r + r := by rw [← h1]; exact Ne.symm hij
      rw [if_pos h1, if_neg h2, if_neg hij, mul_zero]
  · intro k _ hk
    have h1 : i ≠ k + r := fun h => hk (eq_sub_of_add_eq h.symm)
    simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma weyl_average_ptraceRight' {α : Type} [Fintype α] [DecidableEq α]
    {d : ℕ} [NeZero d] (M : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ∑ p : Fin d × Fin d,
      ((((d * d : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        (tensorState (1 : Matrix α α ℂ) (weylUnitary p.1 p.2) * M *
          (tensorState (1 : Matrix α α ℂ) (weylUnitary p.1 p.2))ᴴ) =
    tensorState (ptraceRight M) ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  have hterm : ∀ r s : Fin d,
      (tensorState (1 : Matrix α α ℂ) (weylUnitary r s) * M *
        (tensorState (1 : Matrix α α ℂ) (weylUnitary r s))ᴴ) (a₁, i₁) (a₂, i₂) =
      phase d ((s.val : ℤ) * ((i₁.val : ℤ) - (i₂.val : ℤ))) *
        M (a₁, i₁ + r) (a₂, i₂ + r) := by
    intro r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorState, kroneckerMap_apply,
      Matrix.one_apply, weylUnitary, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single (i₂ + r)]
      · simp only [↓reduceIte, one_mul, star_phase]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single (i₁ + r)]
          · simp only [↓reduceIte, one_mul]
            have hph : phase d ((s.val : ℤ) * (i₁.val : ℤ)) *
                phase d (-((s.val : ℤ) * (i₂.val : ℤ))) =
                phase d ((s.val : ℤ) * ((i₁.val : ℤ) - (i₂.val : ℤ))) := by
              rw [phase_add]; congr 1; ring
            calc phase d ((s.val : ℤ) * (i₁.val : ℤ)) * M (a₁, i₁ + r) (a₂, i₂ + r) *
                  phase d (-((s.val : ℤ) * (i₂.val : ℤ)))
                = (phase d ((s.val : ℤ) * (i₁.val : ℤ)) *
                    phase d (-((s.val : ℤ) * (i₂.val : ℤ)))) * M (a₁, i₁ + r) (a₂, i₂ + r) := by ring
              _ = _ := by rw [hph]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, phase_sum_fin]
  simp only [tensorState, kroneckerMap_apply, ptraceRight, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte, mul_one]
    have hshift : ∑ r : Fin d, M (a₁, i₁ + r) (a₂, i₁ + r) = ∑ k : Fin d, M (a₁, k) (a₂, k) := by
      exact Equiv.sum_comp (Equiv.addLeft i₁) (fun k => M (a₁, k) (a₂, k))
    rw [← Finset.mul_sum, hshift]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    push_cast
    field_simp [hd0]
  · simp [hi]

private lemma relEntropy_ptraceRight_mono {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {A B : Matrix (α × β) (α × β) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEntropy (ptraceRight A) (ptraceRight B) ≤ relEntropy A B := by
  let d := Fintype.card β
  haveI : NeZero d := ⟨Fintype.card_ne_zero⟩
  let eβ : β ≃ Fin d := Fintype.equivFin β
  let e : (α × β) ≃ (α × Fin d) := Equiv.prodCongr (Equiv.refl α) eβ
  let A' := Matrix.reindex e e A
  let B' := Matrix.reindex e e B
  have hre_pd : ∀ {M : Matrix (α × β) (α × β) ℂ}, M.PosDef → (Matrix.reindex e e M).PosDef := by
    intro M hM
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext p q
      have := congr_fun (congr_fun hM.isHermitian.eq (e.symm p)) (e.symm q)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
    · have hne : x ∘ e ≠ 0 := fun h => hx (by ext p; simpa using congr_fun h (e.symm p))
      have hdot : star x ⬝ᵥ (Matrix.reindex e e M *ᵥ x) = star (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
        simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
          Pi.star_apply, Function.comp_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
      rw [hdot]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
  have hA' : A'.PosDef := hre_pd hA
  have hB' : B'.PosDef := hre_pd hB
  have hptr_eq : ∀ M : Matrix (α × β) (α × β) ℂ, ptraceRight (Matrix.reindex e e M) = ptraceRight M := by
    intro M; ext a₁ a₂
    simp only [ptraceRight, Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    exact eβ.symm.sum_comp (fun b => M (a₁, b) (a₂, b))
  have hrel_re : relEntropy A' B' = relEntropy A B := by
    let P : Matrix (α × Fin d) (α × β) ℂ := fun p q => if e.symm p = q then 1 else 0
    -- Direct check via `cfc_of_orthonormal_expansion` on eigenbases of A, B
    have hcfc_re : ∀ {M : Matrix (α × β) (α × β) ℂ}, M.IsHermitian →
        cfc Real.log (Matrix.reindex e e M) = Matrix.reindex e e (cfc Real.log M) := by
      intro M hM
      let u : α × β → α × Fin d → ℂ := fun k x => (hM.eigenvectorBasis k).ofLp (e.symm x)
      have hu : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
        intro k _ l _
        have hdot : star (u k) ⬝ᵥ u l =
            star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp := by
          simp only [dotProduct, Pi.star_apply, u]
          exact e.symm.sum_comp (fun x =>
            star ((hM.eigenvectorBasis k).ofLp x) * (hM.eigenvectorBasis l).ofLp x)
        rw [hdot, eigenvector_orthonormal hM k l]
      have hM_eq : Matrix.reindex e e M = ∑ k : α × β, (hM.eigenvalues k : ℂ) • proj (u k) := by
        ext x y
        have := congr_fun (congr_fun (spectral_sum hM) (e.symm x)) (e.symm y)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
          proj, vecMulVec_apply, Pi.star_apply, u] using this
      rw [hM_eq, cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu Real.log Real.log_zero]
      ext x y
      have := congr_fun (congr_fun (cfc_spectral_sum hM Real.log) (e.symm x)) (e.symm y)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        proj, vecMulVec_apply, Pi.star_apply, u] using this.symm
    unfold relEntropy
    rw [hcfc_re hA.isHermitian, hcfc_re hB.isHermitian]
    have htr_re : ∀ X Y : Matrix (α × β) (α × β) ℂ,
        (Matrix.reindex e e X * Matrix.reindex e e Y).trace = (X * Y).trace := by
      intro X Y
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [e.symm.sum_comp (fun p => ∑ q : α × Fin d, X p (e.symm q) * Y (e.symm q) p)]
      refine Finset.sum_congr rfl fun p _ => e.symm.sum_comp (fun q => X p q * Y q p)
    rw [Matrix.trace_sub, Matrix.trace_sub, htr_re, htr_re]
  -- Now average over Weyl-Heisenberg unitaries `U_p = 1 ⊗ weylUnitary p.1 p.2`
  let U : Fin d × Fin d → Matrix (α × Fin d) (α × Fin d) ℂ :=
    fun p => tensorState (1 : Matrix α α ℂ) (weylUnitary p.1 p.2)
  have hU_mul : ∀ p, U p * (U p)ᴴ = 1 ∧ (U p)ᴴ * U p = 1 := by
    intro ⟨r, s⟩
    have hconj : (U (r, s))ᴴ = tensorState (1 : Matrix α α ℂ) (weylUnitary r s)ᴴ := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      by_cases ha : a₁ = a₂ <;>
        simp [U, tensorState, kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ha, eq_comm]
    have hmul : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
        tensorState (1 : Matrix α α ℂ) X * tensorState (1 : Matrix α α ℂ) Y =
          tensorState (1 : Matrix α α ℂ) (X * Y) := by
      intro X Y; ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      simp only [Matrix.mul_apply, tensorState, kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · by_cases ha : a₁ = a₂
        · subst ha; simp
        · simp [ha]
      · intro a _ ha; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    have hone : tensorState (1 : Matrix α α ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hi : i₁ = i₂ <;>
        simp [tensorState, kroneckerMap_apply, Matrix.one_apply, ha, hi]
    constructor
    · rw [hconj, hmul, weylUnitary_mul_star, hone]
    · rw [hconj, hmul, weylUnitary_star_mul, hone]
  have hconv := relEntropy_finset_convex Finset.univ
    (fun _ : Fin d × Fin d => ((d * d : ℕ) : ℝ)⁻¹)
    (fun p => U p * A' * (U p)ᴴ) (fun p => U p * B' * (U p)ᴴ)
    (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (mul_pos (NeZero.pos d) (NeZero.pos d))))
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne d) (NeZero.ne d))))
    (fun p _ => posDef_conj_unitary (U p) (hU_mul p).1 (hU_mul p).2 hA')
    (fun p _ => posDef_conj_unitary (U p) (hU_mul p).1 (hU_mul p).2 hB')
  have hrhs_eq : ∑ p : Fin d × Fin d, ((d * d : ℕ) : ℝ)⁻¹ *
      relEntropy (U p * A' * (U p)ᴴ) (U p * B' * (U p)ᴴ) = relEntropy A' B' := by
    have hterm : ∀ p : Fin d × Fin d,
        relEntropy (U p * A' * (U p)ᴴ) (U p * B' * (U p)ᴴ) = relEntropy A' B' := fun p =>
      relEntropy_conj_unitary (U p) (hU_mul p).1 (hU_mul p).2 hA' hB'
    have hdd : (((d * d : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne d) (NeZero.ne d))
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdd, one_mul]
  rw [hrhs_eq, weyl_average_ptraceRight' A', weyl_average_ptraceRight' B', hptr_eq A, hptr_eq B,
    hrel_re] at hconv
  -- Compute relEntropy (tensorState X (d⁻¹ • 1)) (tensorState Y (d⁻¹ • 1)) = relEntropy X Y
  set I_d : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hId_pd : I_d.PosDef := real_smul_posDef Matrix.PosDef.one (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
  have hId_tr : I_d.trace = 1 := by
    simp only [I_d, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hrel_tens : relEntropy (tensorState (ptraceRight A) I_d) (tensorState (ptraceRight B) I_d) =
      relEntropy (ptraceRight A) (ptraceRight B) := by
    have hPA := ptraceRight_posDef hA
    have hPB := ptraceRight_posDef hB
    unfold relEntropy
    rw [cfc_log_tensorState hPA hId_pd, cfc_log_tensorState hPB hId_pd]
    have hsub : tensorState (ptraceRight A) I_d *
          (tensorState (cfc Real.log (ptraceRight A)) 1 + tensorState 1 (cfc Real.log I_d)) -
        tensorState (ptraceRight A) I_d *
          (tensorState (cfc Real.log (ptraceRight B)) 1 + tensorState 1 (cfc Real.log I_d)) =
        tensorState (ptraceRight A) I_d * tensorState (cfc Real.log (ptraceRight A)) 1 -
        tensorState (ptraceRight A) I_d * tensorState (cfc Real.log (ptraceRight B)) 1 := by
      simp [Matrix.mul_add]
    rw [hsub]
    have htr_prod : ∀ X Y : Matrix α α ℂ,
        (tensorState X I_d * tensorState Y 1).trace = (X * Y).trace := by
      intro X Y
      have hmul : tensorState X I_d * tensorState Y 1 = tensorState (X * Y) I_d := by
        ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
        simp only [Matrix.mul_apply, tensorState, kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply]
        calc ∑ x : α, ∑ y : Fin d, X a₁ x * I_d i₁ y * (Y x a₂ * if y = i₂ then 1 else 0)
            = ∑ x : α, (X a₁ x * Y x a₂) * I_d i₁ i₂ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single i₂]
              · simp; ring
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ i₂) h
          _ = (∑ x : α, X a₁ x * Y x a₂) * I_d i₁ i₂ := (Finset.sum_mul _ _ _).symm
      rw [hmul]
      have htr : (tensorState (X * Y) I_d).trace = (X * Y).trace * I_d.trace := by
        simp only [Matrix.trace, Matrix.diag, tensorState, kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [htr, hId_tr, mul_one]
    rw [Matrix.trace_sub, Matrix.trace_sub, htr_prod, htr_prod]
  rwa [hrel_tens] at hconv

private lemma strong_subadditivity_posDef {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : IsDensity ρ) (hρpd : ρ.PosDef) :
    let e := Equiv.prodAssoc α β γ
    let ρBC := ptraceLeft (Matrix.reindex e e ρ)
    let ρAB := ptraceRight ρ
    let ρB := ptraceLeft ρAB
    entropy ρ + entropy ρB ≤ entropy ρAB + entropy ρBC := by
  intro e ρBC ρAB ρB
  have hρe_pd : (Matrix.reindex e e ρ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext p q
      have := congr_fun (congr_fun hρpd.isHermitian.eq (e.symm p)) (e.symm q)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
    · have hne : x ∘ e ≠ 0 := fun h => hx (by ext p; simpa using congr_fun h (e.symm p))
      have hdot : star x ⬝ᵥ (Matrix.reindex e e ρ *ᵥ x) = star (x ∘ e) ⬝ᵥ (ρ *ᵥ (x ∘ e)) := by
        simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
          Pi.star_apply, Function.comp_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
      rw [hdot]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hρpd).2 hne
  have hBC_pd : ρBC.PosDef := ptraceLeft_posDef hρe_pd
  have hAB_pd : ρAB.PosDef := ptraceRight_posDef hρpd
  have hB_pd : ρB.PosDef := ptraceLeft_posDef hAB_pd
  let B : Matrix ((α × β) × γ) ((α × β) × γ) ℂ :=
    Matrix.reindex e.symm e.symm (tensorState (1 : Matrix α α ℂ) ρBC)
  have hB_pd' : B.PosDef := by
    have h1BC := posDef_tensorState (Matrix.PosDef.one : (1 : Matrix α α ℂ).PosDef) hBC_pd
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext p q
      have := congr_fun (congr_fun h1BC.isHermitian.eq (e p)) (e q)
      simpa [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
    · have hne : x ∘ e.symm ≠ 0 := fun h => hx (by ext p; simpa using congr_fun h (e p))
      have hdot : star x ⬝ᵥ (B *ᵥ x) =
          star (x ∘ e.symm) ⬝ᵥ (tensorState (1 : Matrix α α ℂ) ρBC *ᵥ (x ∘ e.symm)) := by
        simp only [B, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
          Pi.star_apply, Function.comp_apply]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
      rw [hdot]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp h1BC).2 hne
  have hptrB : ptraceRight B = tensorState (1 : Matrix α α ℂ) ρB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [B, ptraceRight, Matrix.reindex_apply, Matrix.submatrix_apply, tensorState,
      kroneckerMap_apply, ρB, ρAB, ρBC, ptraceLeft, e, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Matrix.one_apply]
    change ∑ k : γ, (if a₁ = a₂ then (1 : ℂ) else 0) * ∑ k₁ : α, ρ ((k₁, b₁), k) ((k₁, b₂), k) =
        (if a₁ = a₂ then (1 : ℂ) else 0) * ∑ k₁ : α, ∑ k : γ, ρ ((k₁, b₁), k) ((k₁, b₂), k)
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  have hmono := relEntropy_ptraceRight_mono hρpd hB_pd'
  rw [hptrB] at hmono
  -- Evaluate LHS: relEntropy ρAB (1 ⊗ ρB) = (-entropy ρAB + entropy ρB) * log 2
  have hLHS : relEntropy ρAB (tensorState (1 : Matrix α α ℂ) ρB) =
      (-entropy ρAB + entropy ρB) * Real.log 2 := by
    unfold relEntropy
    rw [cfc_log_tensorState Matrix.PosDef.one hB_pd]
    have hlog1 : cfc Real.log (1 : Matrix α α ℂ) = 0 := by
      have h1 : (1 : Matrix α α ℂ) = ∑ k : α, ((1 : ℝ) : ℂ) • proj (fun j => if j = k then 1 else 0) := by
        ext i j
        simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply,
          Pi.star_apply, apply_ite star, star_one, star_zero, smul_eq_mul, one_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
      rw [h1, cfc_of_orthonormal_expansion Finset.univ (fun _ => 1) _ _ Real.log Real.log_zero]
      · simp
      · intro k _ l _
        simp only [dotProduct, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlog1]
    have hzero : tensorState (0 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 0 := by
      ext p q; simp [tensorState, kroneckerMap_apply]
    rw [hzero, zero_add]
    have htr2 : (ρAB * tensorState (1 : Matrix α α ℂ) (cfc Real.log ρB)).trace =
        (ρB * cfc Real.log ρB).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorState, kroneckerMap_apply,
        ρB, ptraceLeft, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_mul]
      calc ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
            ρAB (a, b) (a', b') * (if a' = a then cfc Real.log ρB b' b else 0)
          = ∑ a : α, ∑ b : β, ∑ b' : β, ρAB (a, b) (a, b') * cfc Real.log ρB b' b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by simp [ha']
            · intro h; exact absurd (Finset.mem_univ a) h
        _ = ∑ b : β, ∑ a : α, ∑ b' : β, ρAB (a, b) (a, b') * cfc Real.log ρB b' b := Finset.sum_comm
        _ = ∑ b : β, ∑ b' : β, ∑ a : α, ρAB (a, b) (a, b') * cfc Real.log ρB b' b :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [Matrix.trace_sub, Complex.sub_re, htr2, trace_mul_cfc_log_eq_neg_entropy hAB_pd,
      trace_mul_cfc_log_eq_neg_entropy hB_pd]
    ring
  -- Evaluate RHS: relEntropy ρ B = (-entropy ρ + entropy ρBC) * log 2
  have hRHS : relEntropy ρ B = (-entropy ρ + entropy ρBC) * Real.log 2 := by
    have hcfcB : cfc Real.log B =
        Matrix.reindex e.symm e.symm (tensorState (1 : Matrix α α ℂ) (cfc Real.log ρBC)) := by
      have h1BC := posDef_tensorState (Matrix.PosDef.one : (1 : Matrix α α ℂ).PosDef) hBC_pd
      have hlog1 : cfc Real.log (1 : Matrix α α ℂ) = 0 := by
        have h1 : (1 : Matrix α α ℂ) = ∑ k : α, ((1 : ℝ) : ℂ) • proj (fun j => if j = k then 1 else 0) := by
          ext i j
          simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply,
            Pi.star_apply, apply_ite star, star_one, star_zero, smul_eq_mul, one_mul, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hij : i = j <;> simp [hij]
        rw [h1, cfc_of_orthonormal_expansion Finset.univ (fun _ => 1) _ _ Real.log Real.log_zero]
        · simp
        · intro k _ l _
          simp only [dotProduct, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcfc1BC : cfc Real.log (tensorState (1 : Matrix α α ℂ) ρBC) =
          tensorState (1 : Matrix α α ℂ) (cfc Real.log ρBC) := by
        rw [cfc_log_tensorState Matrix.PosDef.one hBC_pd, hlog1]
        have hzero : tensorState (0 : Matrix α α ℂ) (1 : Matrix (β × γ) (β × γ) ℂ) = 0 := by
          ext p q; simp [tensorState, kroneckerMap_apply]
        rw [hzero, zero_add]
      rw [← hcfc1BC]
      let hM := h1BC.isHermitian
      let u : α × (β × γ) → (α × β) × γ → ℂ := fun k x => (hM.eigenvectorBasis k).ofLp (e x)
      have hu : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
        intro k _ l _
        have hdot : star (u k) ⬝ᵥ u l =
            star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp := by
          simp only [dotProduct, Pi.star_apply, u]
          exact e.sum_comp (fun x =>
            star ((hM.eigenvectorBasis k).ofLp x) * (hM.eigenvectorBasis l).ofLp x)
        rw [hdot, eigenvector_orthonormal hM k l]
      have hB_eq : B = ∑ k : α × (β × γ), (hM.eigenvalues k : ℂ) • proj (u k) := by
        ext x y
        have := congr_fun (congr_fun (spectral_sum hM) (e x)) (e y)
        simpa [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
          proj, vecMulVec_apply, Pi.star_apply, u] using this
      rw [hB_eq, cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu Real.log Real.log_zero]
      ext x y
      have := congr_fun (congr_fun (cfc_spectral_sum hM Real.log) (e x)) (e y)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        proj, vecMulVec_apply, Pi.star_apply, u] using this.symm
    unfold relEntropy
    rw [hcfcB]
    have htr2 : (ρ * Matrix.reindex e.symm e.symm (tensorState (1 : Matrix α α ℂ) (cfc Real.log ρBC))).trace =
        (ρBC * cfc Real.log ρBC).trace := by
      have hre : (ρ * Matrix.reindex e.symm e.symm (tensorState (1 : Matrix α α ℂ) (cfc Real.log ρBC))).trace =
          (Matrix.reindex e e ρ * tensorState (1 : Matrix α α ℂ) (cfc Real.log ρBC)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun q _ => by simp
      rw [hre]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorState, kroneckerMap_apply,
        ρBC, ptraceLeft, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_mul]
      calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ a' : α, ∑ b' : β, ∑ c' : γ,
            Matrix.reindex e e ρ (a, b, c) (a', b', c') *
              (if a' = a then cfc Real.log ρBC (b', c') (b, c) else 0)
          = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ b' : β, ∑ c' : γ,
            Matrix.reindex e e ρ (a, b, c) (a, b', c') * cfc Real.log ρBC (b', c') (b, c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp [ha']
            · intro h; exact absurd (Finset.mem_univ a) h
        _ = ∑ b : β, ∑ c : γ, ∑ b' : β, ∑ c' : γ, ∑ a : α,
            Matrix.reindex e e ρ (a, b, c) (a, b', c') * cfc Real.log ρBC (b', c') (b, c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    rw [Matrix.trace_sub, Complex.sub_re, htr2, trace_mul_cfc_log_eq_neg_entropy hρpd,
      trace_mul_cfc_log_eq_neg_entropy hBC_pd]
    ring
  rw [hLHS, hRHS] at hmono
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

private lemma strong_subadditivity {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    {ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ} (hρ : IsDensity ρ) :
    let e := Equiv.prodAssoc α β γ
    let ρBC := ptraceLeft (Matrix.reindex e e ρ)
    let ρAB := ptraceRight ρ
    let ρB := ptraceLeft ρAB
    entropy ρ + entropy ρB ≤ entropy ρAB + entropy ρBC := by
  intro e ρBC ρAB ρB
  let f : ℝ → Matrix ((α × β) × γ) ((α × β) × γ) ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • ρ + ((t / (Fintype.card ((α × β) × γ) : ℝ) : ℝ) : ℂ) • 1
  have hda : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdb : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdc : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_abc : (Fintype.card ((α × β) × γ) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * (Fintype.card γ : ℝ) := by
    simp [Fintype.card_prod]
  have hcard_ab : (Fintype.card (α × β) : ℝ) = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    simp [Fintype.card_prod]
  have hcard_bc : (Fintype.card (β × γ) : ℝ) = (Fintype.card β : ℝ) * (Fintype.card γ : ℝ) := by
    simp [Fintype.card_prod]
  have hf_AB : ∀ t : ℝ, ptraceRight (f t) =
      ((1 - t : ℝ) : ℂ) • ρAB + ((t / (Fintype.card (α × β) : ℝ) : ℝ) : ℂ) • 1 := by
    intro t; ext p q
    simp only [f, ptraceRight, ρAB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Prod.mk.injEq, and_true]
    congr 1
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcard_abc, hcard_ab]; push_cast; field_simp [ne_of_gt hda, ne_of_gt hdb, ne_of_gt hdc]
    · simp [hpq]
  have hf_B : ∀ t : ℝ, ptraceLeft (ptraceRight (f t)) =
      ((1 - t : ℝ) : ℂ) • ρB + ((t / (Fintype.card β : ℝ) : ℝ) : ℂ) • 1 := by
    intro t; rw [hf_AB t]; ext b₁ b₂
    simp only [ptraceLeft, ρB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Prod.mk.injEq, true_and]
    congr 1
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcard_ab]; push_cast; field_simp [ne_of_gt hda, ne_of_gt hdb]
    · simp [hb]
  have hf_BC : ∀ t : ℝ, ptraceLeft (Matrix.reindex e e (f t)) =
      ((1 - t : ℝ) : ℂ) • ρBC + ((t / (Fintype.card (β × γ) : ℝ) : ℝ) : ℂ) • 1 := by
    intro t; ext p q
    simp only [f, ptraceLeft, ρBC, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply]
    congr 1
    have hkey : ∀ a : α, (e.symm (a, p) = e.symm (a, q)) ↔ p = q := fun a => by
      simp [e, Prod.ext_iff]
    simp_rw [hkey]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcard_abc, hcard_bc]; push_cast; field_simp [ne_of_gt hda, ne_of_gt hdb, ne_of_gt hdc]
    · simp [hpq]
  have hρAB : IsDensity ρAB := ⟨ptraceRight_posSemidef hρ.1, by rw [trace_ptraceRight, hρ.2]⟩
  have hρB : IsDensity ρB := ⟨ptraceLeft_posSemidef hρAB.1, by rw [trace_ptraceLeft, hρAB.2]⟩
  have hρBC : IsDensity ρBC := by
    have hre : IsDensity (Matrix.reindex e e ρ) := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x => ?_⟩
        · ext p q
          have := congr_fun (congr_fun hρ.1.isHermitian.eq (e.symm p)) (e.symm q)
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
        · have hdot : star x ⬝ᵥ (Matrix.reindex e e ρ *ᵥ x) = star (x ∘ e) ⬝ᵥ (ρ *ᵥ (x ∘ e)) := by
            simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
              Pi.star_apply, Function.comp_apply]
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
          rw [hdot]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 _
      · rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact e.symm.sum_comp (fun p => ρ p p)
    exact ⟨ptraceLeft_posSemidef hre.1, by rw [trace_ptraceLeft, hre.2]⟩
  have htend_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_mix : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {σ : Matrix ι ι ℂ} (hσ : IsDensity σ),
      Tendsto (fun n : ℕ => entropy (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) • σ +
        ((((n : ℝ) + 2)⁻¹ / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1)) atTop (𝓝 (entropy σ)) := by
    intro ι _ _ _ σ hσ
    simp_rw [show ∀ t : ℝ, entropy (((1 - t : ℝ) : ℂ) • σ +
        ((t / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1) = _ from fun _ => entropy_mix_id hσ]
    have hcont : Continuous (fun t : ℝ =>
        (∑ k : ι, Real.negMulLog ((1 - t) * hσ.1.isHermitian.eigenvalues k +
          t / (Fintype.card ι : ℝ))) / Real.log 2) := by
      refine Continuous.div_const (continuous_finsetSum _ fun k _ => ?_) _
      exact Real.continuous_negMulLog.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.div_const _))
    have h0 : (∑ k : ι, Real.negMulLog ((1 - 0) * hσ.1.isHermitian.eigenvalues k +
        0 / (Fintype.card ι : ℝ))) / Real.log 2 = entropy σ := by
      simp [entropy_eq_sum_eigenvalues hσ.1.isHermitian]
    rw [← h0]
    exact (hcont.tendsto 0).comp htend_seq
  have hL : Tendsto (fun n : ℕ => entropy (f (((n : ℝ) + 2)⁻¹)) +
      entropy (ptraceLeft (ptraceRight (f (((n : ℝ) + 2)⁻¹))))) atTop
      (𝓝 (entropy ρ + entropy ρB)) := by
    simp_rw [hf_B]
    exact (hlim_mix hρ).add (hlim_mix hρB)
  have hR : Tendsto (fun n : ℕ => entropy (ptraceRight (f (((n : ℝ) + 2)⁻¹))) +
      entropy (ptraceLeft (Matrix.reindex e e (f (((n : ℝ) + 2)⁻¹))))) atTop
      (𝓝 (entropy ρAB + entropy ρBC)) := by
    simp_rw [hf_AB, hf_BC]
    exact (hlim_mix hρAB).add (hlim_mix hρBC)
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => ?_)
  set t : ℝ := ((n : ℝ) + 2)⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by positivity)
  have ht1 : t < 1 := by rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpd : (f t).PosDef := posDef_mix_id hρ.1 ht0 ht1
  have htr : (f t).trace = 1 := by
    simp only [f, Matrix.trace_add, Matrix.trace_smul, hρ.2, Matrix.trace_one, smul_eq_mul, mul_one]
    have hne : (Fintype.card ((α × β) × γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    push_cast; field_simp [hne]; ring
  exact strong_subadditivity_posDef ⟨hpd.posSemidef, htr⟩ hpd

/-! ## Section 3: Data processing inequality for coherent information and Quantum Fano -/

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace :=
        Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma isChannel_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F)
    {X : Matrix a a ℂ} (hX : X.PosSemidef) : (F X).PosSemidef := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  rw [hA_eq]
  refine posSemidef_sum Finset.univ _ fun i _ => ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
  refine ⟨?_, fun v => ?_⟩
  · change (A i * X * (A i)ᴴ)ᴴ = A i * X * (A i)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.1.eq, Matrix.mul_assoc]
  · have hdot : star v ⬝ᵥ ((A i * X * (A i)ᴴ) *ᵥ v) =
        star ((A i)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((A i)ᴴ *ᵥ v)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x : b, ∑ y : b, ∑ p : a, ∑ q : a,
            star (v x) * (A i x q * X q p * star (A i y p) * v y)
          = ∑ x : b, ∑ q : a, ∑ y : b, ∑ p : a,
            star (v x) * (A i x q * X q p * star (A i y p) * v y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y : b, ∑ q : a, ∑ p : a,
              star (v x) * (A i x q * X q p * star (A i y p) * v y)
            · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q : a, ∑ p : a, ∑ y : b, ∑ x : b,
            A i x q * star (v x) * (X q p * (star (A i y p) * v y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            trans ∑ x : b, ∑ p : a, ∑ y : b,
              star (v x) * (A i x q * X q p * star (A i y p) * v y)
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hdot]; exact hX.2 _

private lemma isChannel_idTensor {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) : IsChannel (idTensor r F) := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  refine ⟨k, fun i => Matrix.kroneckerMap (· * ·) (1 : Matrix r r ℂ) (A i), fun X => ?_, ?_⟩
  · ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    simp only [idTensor]
    change F (Matrix.of fun k l => X (r₁, k) (r₂, l)) b₁ b₂ = _
    rw [hA_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul, star_one]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r' _ hr'; refine Finset.sum_eq_zero fun a₁ _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro r' _ hr'; refine Finset.sum_eq_zero fun a₂ _ => by simp [Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ r₂) h
  · ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin k, ∑ r' : r, ∑ b' : b,
        star ((if r' = r₁ then (1 : ℂ) else 0) * A i b' a₁) *
          ((if r' = r₂ then (1 : ℂ) else 0) * A i b' a₂) =
        (if r₁ = r₂ then 1 else 0) * ∑ b' : b, star (A i b' a₁) * A i b' a₂ := by
      intro i
      rw [Finset.sum_eq_single r₁]
      · by_cases hr : r₁ = r₂
        · subst hr; simp
        · simp [hr]
      · intro r' _ hr'; refine Finset.sum_eq_zero fun b' _ => by simp [hr']
      · intro h; exact absurd (Finset.mem_univ r₁) h
    simp_rw [h1, ← Finset.mul_sum]
    have htp := congr_fun (congr_fun hA_tp a₁) a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at htp
    rw [htp]
    by_cases hr : r₁ = r₂ <;> by_cases ha : a₁ = a₂ <;> simp [hr, ha]

private lemma ptraceLeft_purificationProj {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    ptraceLeft (purificationProj ρ) = ρ := by
  have hH := hρ.1.isHermitian
  have hsq : cfc Real.sqrt ρ * (cfc Real.sqrt ρ)ᴴ = ρ := by
    rw [cfc_spectral_sum hH Real.sqrt, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      (proj_isHermitian _).eq, proj_mul_proj]
    have hinner : ∀ k : a,
        ∑ l : a,
          (Real.sqrt (hH.eigenvalues k) : ℂ) •
            ((Real.sqrt (hH.eigenvalues l) : ℂ) •
              ((star (hH.eigenvectorBasis l).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp) •
                vecMulVec (hH.eigenvectorBasis l).ofLp (star (hH.eigenvectorBasis k).ofLp))) =
        (hH.eigenvalues k : ℂ) • proj (hH.eigenvectorBasis k).ofLp := by
      intro k
      rw [Finset.sum_eq_single k]
      · rw [eigenvector_orthonormal hH k k, if_pos rfl, one_smul, smul_smul]
        congr 1; norm_cast; exact Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg k)
      · intro l _ hlk
        rw [eigenvector_orthonormal hH l k, if_neg hlk, zero_smul, smul_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    exact (spectral_sum hH).symm
  ext i j
  have hij := congr_fun (congr_fun hsq i) j
  simpa [ptraceLeft, purificationProj, purification, vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply] using hij

private lemma isDensity_purificationProj {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) : IsDensity (purificationProj ρ) := by
  refine ⟨proj_posSemidef _, ?_⟩
  rw [← trace_ptraceLeft, ptraceLeft_purificationProj hρ, hρ.2]

private lemma isChannel_linear {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) :
    (∀ X Y, F (X + Y) = F X + F Y) ∧ (∀ s : Finset a, ∀ f : a → Matrix a a ℂ,
      F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i)) := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  refine ⟨fun X Y => by simp [hA_eq, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib],
    fun s f => ?_⟩
  simp only [hA_eq, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

private lemma ptraceLeft_idTensor {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) (X : Matrix (r × a) (r × a) ℂ) :
    ptraceLeft (idTensor r F X) = F (ptraceLeft X) := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  ext i j
  simp only [ptraceLeft, idTensor]
  rw [hA_eq (ptraceLeft X)]
  have hL : ∀ r' : r, F (Matrix.of fun k l => X (r', k) (r', l)) i j =
      ∑ m : Fin k, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) := by
    intro r'; rw [hA_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.sum_mul]
  change ∑ r' : r, F (Matrix.of fun k l => X (r', k) (r', l)) i j = _
  simp_rw [hL]
  simp only [ptraceLeft, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc ∑ r' : r, ∑ m : Fin k, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l)
      = ∑ m : Fin k, ∑ r' : r, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_comm
    _ = ∑ m : Fin k, ∑ l : a, ∑ r' : r, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m : Fin k, ∑ l : a, ∑ t : a, ∑ r' : r, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

private lemma idTensor_comp {r a b c : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (D : Op b c) (E : Op a b) (X : Matrix (r × a) (r × a) ℂ) :
    idTensor r (D ∘ E) X = idTensor r D (idTensor r E X) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rfl

private lemma coherentInfo_data_processing {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ)
    {E : Op a b} (hE : IsChannel E) {D : Op b c} (hD : IsChannel D) :
    coherentInfo ρ (D ∘ E) ≤ coherentInfo ρ E := by
  haveI : Nonempty a := by
    by_contra h; rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  obtain ⟨m, K, hK_eq, hK_tp⟩ := hD
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hEρ_tr : (E ρ).trace = 1 := by rw [isChannel_trace hE, hρ.2]
    have h0 : ∑ i : Fin 0, (K i)ᴴ * K i = 0 := by simp
    rw [h0] at hK_tp
    have : (E ρ).trace = (0 * E ρ).trace := by rw [hK_tp, Matrix.one_mul]
    simp at this; rw [hEρ_tr] at this; exact one_ne_zero this
  haveI : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  haveI : Nonempty c := by
    by_contra hc; rw [not_nonempty_iff] at hc
    have htr : (D (E ρ)).trace = 0 := by simp [Matrix.trace]
    rw [isChannel_trace ⟨m, K, hK_eq, hK_tp⟩, isChannel_trace hE, hρ.2] at htr
    exact one_ne_zero htr
  have hDE : IsChannel (D ∘ E) := by
    obtain ⟨kE, AE, hAE_eq, hAE_tp⟩ := hE
    refine ⟨m * kE, fun idx => K (finProdFinEquiv.symm idx).1 * AE (finProdFinEquiv.symm idx).2,
      fun X => ?_, ?_⟩
    · simp only [Function.comp_apply, hK_eq, hAE_eq]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
      rw [Finset.sum_comm]
      calc ∑ j : Fin kE, ∑ i : Fin m, (AE j)ᴴ * (K i)ᴴ * (K i * AE j)
          = ∑ j : Fin kE, (AE j)ᴴ * (∑ i : Fin m, (K i)ᴴ * K i) * AE j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]
        _ = 1 := by simp_rw [hK_tp, Matrix.mul_one]; exact hAE_tp
  -- Stinespring isometry V : b → c × Fin m
  let V : Matrix (c × Fin m) b ℂ := fun p x => K p.2 p.1 x
  have hV_iso : Vᴴ * V = 1 := by
    ext x y
    have htp := congr_fun (congr_fun hK_tp x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type_right]
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, V] using htp
  -- Lift to W : a × b → (a × c) × Fin m
  let W : Matrix ((a × c) × Fin m) (a × b) ℂ :=
    fun p q => if p.1.1 = q.1 then K p.2 p.1.2 q.2 else 0
  have hW_iso : Wᴴ * W = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    simp only [W]
    rw [Finset.sum_eq_single a₁]
    · by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [Finset.sum_comm]
        have htp := congr_fun (congr_fun hK_tp b₁) b₂
        simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using htp
      · rw [if_neg (by simp [ha])]
        refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun i _ => by simp [ha]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun i _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ a₁) h
  let σ : Matrix (a × b) (a × b) ℂ := idTensor a E (purificationProj ρ)
  have hσ_dens : IsDensity σ :=
    ⟨isChannel_posSemidef (isChannel_idTensor hE) (isDensity_purificationProj hρ).1,
     by rw [isChannel_trace (isChannel_idTensor hE), (isDensity_purificationProj hρ).2]⟩
  let τ : Matrix ((a × c) × Fin m) ((a × c) × Fin m) ℂ := W * σ * Wᴴ
  have hτ_dens : IsDensity τ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · change (W * σ * Wᴴ)ᴴ = W * σ * Wᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hσ_dens.1.isHermitian.eq, Matrix.mul_assoc]
      · have hdot : star x ⬝ᵥ ((W * σ * Wᴴ) *ᵥ x) = star (Wᴴ *ᵥ x) ⬝ᵥ (σ *ᵥ (Wᴴ *ᵥ x)) := by
          simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          calc ∑ p, ∑ q, ∑ u, ∑ v, star (x p) * (W p v * σ v u * star (W q u) * x q)
              = ∑ p, ∑ v, ∑ q, ∑ u, star (x p) * (W p v * σ v u * star (W q u) * x q) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                trans ∑ q, ∑ v, ∑ u, star (x p) * (W p v * σ v u * star (W q u) * x q)
                · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
                · exact Finset.sum_comm
            _ = ∑ v, ∑ u, ∑ q, ∑ p, W p v * star (x p) * (σ v u * (star (W q u) * x q)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                trans ∑ p, ∑ u, ∑ q, star (x p) * (W p v * σ v u * star (W q u) * x q)
                · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        rw [hdot]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_dens.1).2 _
    · calc (W * σ * Wᴴ).trace = (Wᴴ * (W * σ)).trace := Matrix.trace_mul_comm _ _
        _ = ((Wᴴ * W) * σ).trace := by rw [Matrix.mul_assoc]
        _ = σ.trace := by rw [hW_iso, Matrix.one_mul]
        _ = 1 := hσ_dens.2
  have hssa := strong_subadditivity hτ_dens
  -- Match the 4 entropies in `hssa`:
  have h_ent_τ : entropy τ = entropy σ := entropy_conj_isometry W hW_iso hσ_dens.1.isHermitian
  have h_τ_ac : ptraceRight τ = idTensor a (D ∘ E) (purificationProj ρ) := by
    rw [idTensor_comp]
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [τ, ptraceRight, idTensor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    change _ = D (Matrix.of fun k l => E (fun k l => purificationProj ρ (a₁, k) (a₂, l)) k l) c₁ c₂
    rw [hK_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, W]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · simp [σ, idTensor]
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b₁ _ => by simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha']
    · intro h; exact absurd (Finset.mem_univ a₂) h
  have h_τ_c : ptraceLeft (ptraceRight τ) = (D ∘ E) ρ := by
    rw [h_τ_ac, ptraceLeft_idTensor hDE, ptraceLeft_purificationProj hρ]
  have h_τ_cm : ptraceLeft (Matrix.reindex (Equiv.prodAssoc a c (Fin m)) (Equiv.prodAssoc a c (Fin m)) τ) =
      V * E ρ * Vᴴ := by
    have hEρ : E ρ = ptraceLeft σ := by
      rw [ptraceLeft_idTensor hE, ptraceLeft_purificationProj hρ]
    rw [hEρ]
    ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
    simp only [ptraceLeft, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      τ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp only [W, V]
    calc ∑ a' : a, ∑ x : a, ∑ b₂ : b, (∑ y : a, ∑ b₁ : b,
          (if a' = y then K i₁ c₁ b₁ else 0) * σ (y, b₁) (x, b₂)) *
            star (if a' = x then K i₂ c₂ b₂ else 0)
        = ∑ a' : a, ∑ b₂ : b, ∑ b₁ : b, K i₁ c₁ b₁ * σ (a', b₁) (a', b₂) * star (K i₂ c₂ b₂) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single a']
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Finset.sum_eq_single a']
            · simp [Finset.sum_mul]
            · intro y _ hy; refine Finset.sum_eq_zero fun b₁ _ => by simp [Ne.symm hy]
            · intro h; exact absurd (Finset.mem_univ a') h
          · intro x _ hx; refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ a') h
      _ = ∑ b₂ : b, ∑ b₁ : b, ∑ a' : a, K i₁ c₁ b₁ * σ (a', b₁) (a', b₂) * star (K i₂ c₂ b₂) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
      _ = ∑ b₂ : b, (∑ b₁ : b, K i₁ c₁ b₁ * ∑ a' : a, σ (a', b₁) (a', b₂)) * star (K i₂ c₂ b₂) := by
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have h_ent_cm : entropy (ptraceLeft (Matrix.reindex (Equiv.prodAssoc a c (Fin m))
      (Equiv.prodAssoc a c (Fin m)) τ)) = entropy (E ρ) := by
    rw [h_τ_cm]
    exact entropy_conj_isometry V hV_iso (isChannel_posSemidef hE hρ.1).isHermitian
  dsimp only at hssa
  rw [h_ent_τ, h_τ_c, h_τ_ac, h_ent_cm] at hssa
  unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
  have htrE : (E ρ).trace = 1 := by rw [isChannel_trace hE, hρ.2]
  have htrDE : ((D ∘ E) ρ).trace = 1 := by rw [isChannel_trace hDE, hρ.2]
  have htr_idDE : (idTensor a (D ∘ E) (purificationProj ρ)).trace = 1 := by
    rw [isChannel_trace (isChannel_idTensor hDE), (isDensity_purificationProj hρ).2]
  rw [htrE, htrDE, htr_idDE, show (idTensor a E (purificationProj ρ)).trace = 1 from hσ_dens.2]
  simp only [inv_one, one_smul]
  linarith


end CoherentInfoDPI

/-- Quantum data processing inequality for coherent information (Schumacher--Nielsen 1996;
Barnum--Smolin--Terhal, Sec. II, p. 8): post-processing a quantum channel `E` by any
trace-preserving completely positive channel `D` cannot increase coherent information,
`I(ρ, D ∘ E) ≤ I(ρ, E)`. -/
theorem solution {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ)
    (E : Op a b) (hE : IsChannel E) (D : Op b c) (hD : IsChannel D) :
    coherentInfo ρ (D ∘ E) ≤ coherentInfo ρ E :=
  CoherentInfoDPI.coherentInfo_data_processing hρ hE hD
