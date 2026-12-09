-- Prove2me | solution 1 for QCapNoEncoding.eq_58
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T19:13:26.389027+00:00
-- url     : https://prove2.me/submissions/1865a5b0-e8e1-47fd-960e-3e7ed013d99b

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Eq58Proof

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

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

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

private lemma entropy_transpose {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy Mᵀ = entropy M := by
  let u : ι → ι → ℂ := fun k => star (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis l).ofLp ⬝ᵥ (hM.eigenvectorBasis k).ofLp := by
      simp only [dotProduct, u, star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot, eigenvector_orthonormal hM l k]
    by_cases hkl : k = l <;> simp [hkl, eq_comm]
  have hMT : Mᵀ = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext x y
    have hspec := congr_fun (congr_fun (spectral_sum hM) y) x
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
      vecMulVec_apply, Pi.star_apply, u, star_star] at hspec ⊢
    rw [hspec]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hMT, entropy_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu,
    entropy_eq_sum_eigenvalues hM]

private lemma dotProduct_conjTranspose_mulVec' {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) (v w : α → ℂ) :
    star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ w) = star v ⬝ᵥ ((M * Mᴴ) *ᵥ w) := by
  simp only [dotProduct, mulVec, Matrix.conjTranspose_apply, Matrix.mul_apply,
    star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  trans ∑ b : β, ∑ a : α, ∑ c : α, star (v a) * (M a b * star (M c b) * w c)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private lemma entropy_mul_conjTranspose_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) :
    entropy (Mᴴ * M) = entropy (M * Mᴴ) := by
  have hA : (M * Mᴴ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · change (M * Mᴴ)ᴴ = M * Mᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [← dotProduct_conjTranspose_mulVec' M x x]
      exact Finset.sum_nonneg fun b _ => star_mul_self_nonneg _
  have hAH : (M * Mᴴ).IsHermitian := hA.isHermitian
  let s : Finset α := Finset.univ.filter (fun k => 0 < hAH.eigenvalues k)
  let u : α → β → ℂ := fun k =>
    (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp)
  have hv_eig : ∀ k : α, (M * Mᴴ) *ᵥ (hAH.eigenvectorBasis k).ofLp =
      (hAH.eigenvalues k : ℂ) • (hAH.eigenvectorBasis k).ofLp := fun k => by
    simpa [Complex.real_smul] using hAH.mulVec_eigenvectorBasis k
  have hu_ortho : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k hk l hl
    have hkpos : 0 < hAH.eigenvalues k := (Finset.mem_filter.mp hk).2
    have h1 : star (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) ⬝ᵥ
        (Mᴴ *ᵥ (hAH.eigenvectorBasis l).ofLp) =
        (hAH.eigenvalues l : ℂ) * (if k = l then 1 else 0) := by
      rw [dotProduct_conjTranspose_mulVec', hv_eig l, dotProduct_smul, smul_eq_mul,
        eigenvector_orthonormal hAH k l, mul_comm]
    have h2 : star (u k) ⬝ᵥ u l =
        (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (hAH.eigenvalues l))⁻¹ : ℝ) : ℂ) *
        (star (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) ⬝ᵥ
          (Mᴴ *ᵥ (hAH.eigenvectorBasis l).ofLp)) := by
      simp only [u, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      ring
    rw [h2, h1]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hkpos), inv_mul_cancel₀ (ne_of_gt hkpos)]
    · simp [hkl]
  have hB_eq : Mᴴ * M = ∑ k ∈ s, (hAH.eigenvalues k : ℂ) • proj (u k) := by
    have hI : (1 : Matrix α α ℂ) = ∑ k : α, proj (hAH.eigenvectorBasis k).ofLp := by
      have hU := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
      ext i j
      have hij := congr_fun (congr_fun hU i) j
      simpa [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply,
        Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using hij.symm
    have hmul : Mᴴ * M = ∑ k : α, proj (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) := by
      ext x y
      have h1 : (Mᴴ * M) x y = ∑ a : α, ∑ c : α, star (M a x) * ((1 : Matrix α α ℂ) a c * M c y) := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      rw [h1]
      simp_rw [hI, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply, Finset.sum_mul,
        Finset.mul_sum]
      simp only [mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      trans ∑ k : α, ∑ a : α, ∑ c : α,
          star (M a x) * ((hAH.eigenvectorBasis k).ofLp a *
            star ((hAH.eigenvectorBasis k).ofLp c) * M c y)
      · trans ∑ a : α, ∑ k : α, ∑ c : α,
            star (M a x) * ((hAH.eigenvectorBasis k).ofLp a *
              star ((hAH.eigenvectorBasis k).ofLp c) * M c y)
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hmul, ← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkpos : 0 < hAH.eigenvalues k := (Finset.mem_filter.mp hk).2
      ext x y
      simp only [Matrix.smul_apply, proj, vecMulVec_apply, u, Pi.smul_apply, smul_eq_mul,
        star_smul, Complex.star_def, Complex.conj_ofReal]
      have hfac : (hAH.eigenvalues k : ℂ) *
          (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hkpos),
          mul_inv_cancel₀ (ne_of_gt hkpos)]
      calc (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) x *
            star ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) y)
          = 1 * ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) x *
            star ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) y)) := (one_mul _).symm
        _ = ((hAH.eigenvalues k : ℂ) *
              (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ)) *
              ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) x *
              star ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) y)) := by rw [hfac]
        _ = (hAH.eigenvalues k : ℂ) *
              ((((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) *
                (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) x *
              ((((Real.sqrt (hAH.eigenvalues k))⁻¹ : ℝ) : ℂ) *
                star ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) y))) := by ring
    · intro k _ hks
      have hk0 : hAH.eigenvalues k = 0 :=
        le_antisymm (by simpa [s] using hks) (hA.eigenvalues_nonneg k)
      have hzero : Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp = 0 := by
        have hnorm : star (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) ⬝ᵥ
            (Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) = 0 := by
          rw [dotProduct_conjTranspose_mulVec', hv_eig k, hk0]; simp
        ext b
        have hre : (∑ j : β, Complex.normSq ((Mᴴ *ᵥ (hAH.eigenvectorBasis k).ofLp) j)) = 0 := by
          have h1 := congr_arg Complex.re hnorm
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
          hre b (Finset.mem_univ b)
        exact Complex.normSq_eq_zero.mp hterm
      simp [proj, hzero]
  rw [hB_eq, entropy_of_orthonormal_expansion s hAH.eigenvalues u hu_ortho,
    entropy_eq_sum_eigenvalues hAH]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  intro k _ hks
  have hk0 : hAH.eigenvalues k = 0 :=
    le_antisymm (by simpa [s] using hks) (hA.eigenvalues_nonneg k)
  simp [hk0]

private lemma entropy_ptraceLeft_eq_ptraceRight_proj {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : α × β → ℂ) :
    entropy (ptraceLeft (proj ψ)) = entropy (ptraceRight (proj ψ)) := by
  let M : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceRight (proj ψ) = M * Mᴴ := by
    ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply, M]
  have hL : (ptraceLeft (proj ψ))ᵀ = Mᴴ * M := by
    ext b b'
    rw [Matrix.transpose_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, M]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hLH : (ptraceLeft (proj ψ)).IsHermitian := by
    ext b b'
    simp [ptraceLeft, proj, vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [← entropy_transpose hLH, hL, hR, entropy_mul_conjTranspose_eq]

private lemma entropy_block_diag {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {β : α → Type} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (w : α → ℝ) (ρ : ∀ a, Matrix (β a) (β a) ℂ) (hρ : ∀ a, IsDensity (ρ a))
    (V : ∀ a, Matrix ι (β a) ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if h : a = b then h ▸ (1 : Matrix (β a) (β a) ℂ) else 0) :
    entropy (∑ a : α, (w a : ℂ) • (V a * ρ a * (V a)ᴴ)) =
      ∑ a : α, w a * entropy (ρ a) + (∑ a : α, Real.negMulLog (w a)) / Real.log 2 := by
  let u : (Σ a : α, β a) → ι → ℂ := fun p => V p.1 *ᵥ ((hρ p.1).1.isHermitian.eigenvectorBasis p.2).ofLp
  let c : (Σ a : α, β a) → ℝ := fun p => w p.1 * (hρ p.1).1.isHermitian.eigenvalues p.2
  have hu : ∀ p ∈ (Finset.univ : Finset (Σ a : α, β a)),
      ∀ q ∈ (Finset.univ : Finset (Σ a : α, β a)),
      star (u p) ⬝ᵥ u q = if p = q then 1 else 0 := by
    intro ⟨a, i⟩ _ ⟨b, j⟩ _
    have hdot : star (u ⟨a, i⟩) ⬝ᵥ u ⟨b, j⟩ =
        star ((hρ a).1.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
          (((V a)ᴴ * V b) *ᵥ ((hρ b).1.isHermitian.eigenvectorBasis j).ofLp) := by
      simp only [u, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      trans ∑ x : ι, ∑ y : β a, ∑ z : β b,
          star (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp y) *
            (star (V a x y) * V b x z * ((hρ b).1.isHermitian.eigenvectorBasis j).ofLp z)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hdot, hV a b]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceDIte, Matrix.one_mulVec, eigenvector_orthonormal, Sigma.mk.inj_iff,
        heq_eq_eq, true_and]
    · simp [hab]
  have hM : ∑ a : α, (w a : ℂ) • (V a * ρ a * (V a)ᴴ) =
      ∑ p : (Σ a : α, β a), (c p : ℂ) • proj (u p) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext x y
    conv_lhs => rw [spectral_sum (hρ a).1.isHermitian]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
      proj, vecMulVec_apply, u, mulVec, dotProduct, c, Complex.ofReal_mul, smul_eq_mul,
      star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ z : β a, ∑ k : β a, ∑ i : β a,
          (w a : ℂ) * (V a x k * (((hρ a).1.isHermitian.eigenvalues i : ℂ) *
            (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp k *
              star (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp z))) * star (V a y z))
        = ∑ z : β a, ∑ i : β a, ∑ k : β a,
          (w a : ℂ) * (V a x k * (((hρ a).1.isHermitian.eigenvalues i : ℂ) *
            (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp k *
              star (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp z))) * star (V a y z)) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ i : β a, ∑ z : β a, ∑ k : β a,
          (w a : ℂ) * (V a x k * (((hρ a).1.isHermitian.eigenvalues i : ℂ) *
            (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp k *
              star (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp z))) * star (V a y z)) :=
          Finset.sum_comm
      _ = ∑ i : β a, ∑ z : β a, ∑ k : β a,
          ((w a : ℂ) * ((hρ a).1.isHermitian.eigenvalues i : ℂ)) *
            (V a x k * ((hρ a).1.isHermitian.eigenvectorBasis i).ofLp k *
              (star (V a y z) * star (((hρ a).1.isHermitian.eigenvectorBasis i).ofLp z))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun k _ => by ring
  rw [hM, entropy_of_orthonormal_expansion Finset.univ c u hu, Fintype.sum_sigma]
  have hinner : ∀ a : α, ∑ i : β a, Real.negMulLog (w a * (hρ a).1.isHermitian.eigenvalues i) =
      w a * (∑ i : β a, Real.negMulLog ((hρ a).1.isHermitian.eigenvalues i)) +
        Real.negMulLog (w a) := by
    intro a
    have hsum1 : ∑ i : β a, (hρ a).1.isHermitian.eigenvalues i = 1 := by
      rw [sum_eigenvalues_eq_trace_re (hρ a).1.isHermitian, (hρ a).2]; simp
    have hterm : ∀ i : β a, Real.negMulLog (w a * (hρ a).1.isHermitian.eigenvalues i) =
        w a * Real.negMulLog ((hρ a).1.isHermitian.eigenvalues i) +
          (hρ a).1.isHermitian.eigenvalues i * Real.negMulLog (w a) := fun i => by
      simp only [Real.negMulLog]
      by_cases hwa : w a = 0
      · simp [hwa]
      · by_cases hl : (hρ a).1.isHermitian.eigenvalues i = 0
        · simp [hl]
        · rw [Real.log_mul hwa hl]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
  simp_rw [c, hinner, Finset.sum_add_distrib, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [entropy_eq_sum_eigenvalues (hρ a).1.isHermitian, mul_div_assoc]

/-! ## Section 2: Klein's inequality and subadditivity of von Neumann entropy -/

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

private lemma trace_ptraceRight {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceRight M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceRight, Fintype.sum_prod_type]

private lemma trace_ptraceLeft {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceLeft M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceLeft, Fintype.sum_prod_type_right]

private lemma klein_inequality {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A.trace - B.trace).re ≤ (Matrix.trace (A * cfc Real.log A - A * cfc Real.log B)).re := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let u : ι → ι → ℂ := fun i => (hAH.eigenvectorBasis i).ofLp
  let v : ι → ι → ℂ := fun j => (hBH.eigenvectorBasis j).ofLp
  let a : ι → ℝ := hAH.eigenvalues
  let b : ι → ℝ := hBH.eigenvalues
  have ha : ∀ i, 0 < a i := fun i => hA.eigenvalues_pos i
  have hb : ∀ j, 0 < b j := fun j => hB.eigenvalues_pos j
  have hp_row : ∀ i : ι, ∑ j : ι, Complex.normSq (star (u i) ⬝ᵥ v j) = 1 := by
    intro i
    have hI : (1 : Matrix ι ι ℂ) = ∑ j : ι, proj (v j) := by
      have hU := Unitary.coe_mul_star_self hBH.eigenvectorUnitary
      ext x y
      have hxy := congr_fun (congr_fun hU x) y
      simpa [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply,
        Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, v] using hxy.symm
    have h1 : star (u i) ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ u i) = 1 := by
      rw [Matrix.one_mulVec]
      simpa [u] using eigenvector_orthonormal hAH i i
    rw [hI, Matrix.sum_mulVec, dotProduct_sum] at h1
    have hre := congr_arg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
    have hconj : star (v j) ⬝ᵥ u i = star (star (u i) ⬝ᵥ v j) := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hconj, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hp_col : ∀ j : ι, ∑ i : ι, Complex.normSq (star (u i) ⬝ᵥ v j) = 1 := by
    intro j
    have hI : (1 : Matrix ι ι ℂ) = ∑ i : ι, proj (u i) := by
      have hU := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
      ext x y
      have hxy := congr_fun (congr_fun hU x) y
      simpa [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply,
        Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, u] using hxy.symm
    have h1 : star (v j) ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v j) = 1 := by
      rw [Matrix.one_mulVec]
      simpa [v] using eigenvector_orthonormal hBH j j
    rw [hI, Matrix.sum_mulVec, dotProduct_sum] at h1
    have hre := congr_arg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
    have hconj : star (v j) ⬝ᵥ u i = star (star (u i) ⬝ᵥ v j) := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have htrAA : (Matrix.trace (A * cfc Real.log A)).re = ∑ i : ι, a i * Real.log (a i) := by
    have hmul_eq : A * cfc Real.log A =
        (∑ k : ι, (a k : ℂ) • proj (u k)) * (∑ k : ι, (Real.log (a k) : ℂ) • proj (u k)) :=
      congrArg₂ (· * ·) (spectral_sum hAH) (cfc_spectral_sum hAH Real.log)
    rw [hmul_eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, proj_mul_proj]
    have hterm : ∀ i j : ι,
        (((Real.log (a i) : ℂ) * ((a j : ℂ) * (star (u j) ⬝ᵥ u i))) •
          vecMulVec (u j) (star (u i))).trace =
        if i = j then ((a i * Real.log (a i) : ℝ) : ℂ) else 0 := by
      intro i j
      rw [Matrix.trace_smul]
      have htrv : (vecMulVec (u j) (star (u i))).trace = star (u i) ⬝ᵥ u j := by
        simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
      rw [htrv, eigenvector_orthonormal hAH j i, eigenvector_orthonormal hAH i j]
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_mul, mul_comm]
      · simp [hij]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have htrAB : (Matrix.trace (A * cfc Real.log B)).re =
      ∑ i : ι, ∑ j : ι, Complex.normSq (star (u i) ⬝ᵥ v j) * (a i * Real.log (b j)) := by
    have hmul_eq : A * cfc Real.log B =
        (∑ i : ι, (a i : ℂ) • proj (u i)) * (∑ j : ι, (Real.log (b j) : ℂ) • proj (v j)) :=
      congrArg₂ (· * ·) (spectral_sum hAH) (cfc_spectral_sum hBH Real.log)
    rw [hmul_eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, proj_mul_proj, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul]
    have htrv : (vecMulVec (u i) (star (v j))).trace = star (v j) ⬝ᵥ u i := by
      simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
    rw [htrv]
    have hconj : star (v j) ⬝ᵥ u i = star (star (u i) ⬝ᵥ v j) := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hconj, smul_eq_mul, mul_assoc (Real.log (b j) : ℂ), mul_assoc (a i : ℂ),
      Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [Matrix.trace_sub, Complex.sub_re, Complex.sub_re, htrAA, htrAB,
    ← sum_eigenvalues_eq_trace_re hAH, ← sum_eigenvalues_eq_trace_re hBH]
  have h1 : ∑ i : ι, a i * Real.log (a i) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (star (u i) ⬝ᵥ v j) * (a i * Real.log (a i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hp_row i, one_mul]
  have h2 : ∑ i : ι, a i = ∑ i : ι, ∑ j : ι, Complex.normSq (star (u i) ⬝ᵥ v j) * a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hp_row i, one_mul]
  have h3 : ∑ j : ι, b j = ∑ i : ι, ∑ j : ι, Complex.normSq (star (u i) ⬝ᵥ v j) * b j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hp_col j, one_mul]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hineq : a i - b j ≤ a i * Real.log (a i) - a i * Real.log (b j) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hb j) (ha i))
    rw [Real.log_div (ne_of_gt (hb j)) (ne_of_gt (ha i))] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (ha i))
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt (ha i)), mul_one] at hmul
    linarith
  have hnn : 0 ≤ Complex.normSq (star (u i) ⬝ᵥ v j) := Complex.normSq_nonneg _
  nlinarith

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
    have hmul_eq : A * cfc Real.log A =
        (∑ k : ι, (hAH.eigenvalues k : ℂ) • proj (hAH.eigenvectorBasis k).ofLp) *
        (∑ k : ι, (Real.log (hAH.eigenvalues k) : ℂ) • proj (hAH.eigenvectorBasis k).ofLp) :=
      congrArg₂ (· * ·) (spectral_sum hAH) (cfc_spectral_sum hAH Real.log)
    rw [hmul_eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, proj_mul_proj]
    have hterm : ∀ i j : ι,
        (((Real.log (hAH.eigenvalues i) : ℂ) * ((hAH.eigenvalues j : ℂ) *
            (star (hAH.eigenvectorBasis j).ofLp ⬝ᵥ (hAH.eigenvectorBasis i).ofLp))) •
          vecMulVec (hAH.eigenvectorBasis j).ofLp (star (hAH.eigenvectorBasis i).ofLp)).trace =
        if i = j then ((hAH.eigenvalues i * Real.log (hAH.eigenvalues i) : ℝ) : ℂ) else 0 := by
      intro i j
      rw [Matrix.trace_smul]
      have htrv : (vecMulVec (hAH.eigenvectorBasis j).ofLp
          (star (hAH.eigenvectorBasis i).ofLp)).trace =
          star (hAH.eigenvectorBasis i).ofLp ⬝ᵥ (hAH.eigenvectorBasis j).ofLp := by
        simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
      rw [htrv, eigenvector_orthonormal hAH j i, eigenvector_orthonormal hAH i j]
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_mul, mul_comm]
      · simp [hij]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  rw [htr, entropy_eq_sum_eigenvalues hAH, ← neg_div,
    div_mul_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
  simp [Real.negMulLog, Finset.sum_neg_distrib]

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

private lemma subadditivity_posDef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty α] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensity ρ) (hρpd : ρ.PosDef) :
    entropy ρ ≤ entropy (ptraceRight ρ) + entropy (ptraceLeft ρ) := by
  have hρ_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hρpd).2
  have hL_pd : (ptraceRight ρ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(ptraceRight_posSemidef hρ.1).isHermitian, fun x hx => ?_⟩
    rw [ptraceRight_quadForm]
    have hne : ∀ k : β, (fun p : α × β => if p.2 = k then x p.1 else 0) ≠ 0 := by
      intro k hk; apply hx; ext a; simpa using congr_fun hk (a, k)
    exact Finset.sum_pos (fun k _ => hρ_dot (hne k)) Finset.univ_nonempty
  have hR_pd : (ptraceLeft ρ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(ptraceLeft_posSemidef hρ.1).isHermitian, fun x hx => ?_⟩
    rw [ptraceLeft_quadForm]
    have hne : ∀ k : α, (fun p : α × β => if p.1 = k then x p.2 else 0) ≠ 0 := by
      intro k hk; apply hx; ext b; simpa using congr_fun hk (k, b)
    exact Finset.sum_pos (fun k _ => hρ_dot (hne k)) Finset.univ_nonempty
  have hB_pd : (tensorState (ptraceRight ρ) (ptraceLeft ρ)).PosDef :=
    posDef_tensorState hL_pd hR_pd
  have htrB : (tensorState (ptraceRight ρ) (ptraceLeft ρ)).trace = 1 := by
    have : (tensorState (ptraceRight ρ) (ptraceLeft ρ)).trace =
        (ptraceRight ρ).trace * (ptraceLeft ρ).trace := by
      simp only [tensorState, Matrix.trace, Matrix.diag, kroneckerMap_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this, trace_ptraceRight, trace_ptraceLeft, hρ.2, mul_one]
  have hklein := klein_inequality hρpd hB_pd
  rw [hρ.2, htrB, sub_self, Complex.zero_re] at hklein
  rw [cfc_log_tensorState hL_pd hR_pd, mul_add, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.add_re] at hklein
  have htr1 : Matrix.trace (ρ * tensorState (cfc Real.log (ptraceRight ρ)) 1) =
      Matrix.trace (ptraceRight ρ * cfc Real.log (ptraceRight ρ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorState, kroneckerMap_apply,
      ptraceRight, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
  have htr2 : Matrix.trace (ρ * tensorState 1 (cfc Real.log (ptraceLeft ρ))) =
      Matrix.trace (ptraceLeft ρ * cfc Real.log (ptraceLeft ρ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorState, kroneckerMap_apply,
      ptraceLeft, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_mul]
    calc ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
          ρ (a, b) (a', b') * (if a' = a then cfc Real.log (ptraceLeft ρ) b' b else 0)
        = ∑ a : α, ∑ b : β, ∑ b' : β, ρ (a, b) (a, b') * cfc Real.log (ptraceLeft ρ) b' b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by simp [ha']
          · intro h; exact absurd (Finset.mem_univ a) h
      _ = ∑ b : β, ∑ a : α, ∑ b' : β, ρ (a, b) (a, b') * cfc Real.log (ptraceLeft ρ) b' b :=
          Finset.sum_comm
      _ = ∑ b : β, ∑ b' : β, ∑ a : α, ρ (a, b) (a, b') * cfc Real.log (ptraceLeft ρ) b' b :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [htr1, htr2, trace_mul_cfc_log_eq_neg_entropy hρpd,
    trace_mul_cfc_log_eq_neg_entropy hL_pd, trace_mul_cfc_log_eq_neg_entropy hR_pd] at hklein
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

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

private lemma subadditivity {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty α] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensity ρ) :
    entropy ρ ≤ entropy (ptraceRight ρ) + entropy (ptraceLeft ρ) := by
  have hda : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdb : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdab : (Fintype.card (α × β) : ℝ) = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    simp [Fintype.card_prod]
  let f : ℝ → Matrix (α × β) (α × β) ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • ρ + ((t / (Fintype.card (α × β) : ℝ) : ℝ) : ℂ) • 1
  have hbound : ∀ t : ℝ, 0 < t → t < 1 →
      entropy (f t) ≤ entropy (ptraceRight (f t)) + entropy (ptraceLeft (f t)) := by
    intro t ht0 ht1
    have hft_psd : (f t).PosDef := by
      have h1 : (((1 - t : ℝ) : ℂ) • ρ).PosSemidef := real_smul_posSemidef hρ.1 (by linarith)
      have hc : 0 < t / (Fintype.card (α × β) : ℝ) := div_pos ht0 (by rw [hdab]; positivity)
      have h2 : (((t / (Fintype.card (α × β) : ℝ) : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)).PosDef := by
        have heq : (((t / (Fintype.card (α × β) : ℝ) : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)) =
            (t / (Fintype.card (α × β) : ℝ)) • (1 : Matrix (α × β) (α × β) ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]
        exact Matrix.PosDef.one.smul hc
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨h1.isHermitian.add h2.isHermitian, fun x hx => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]
      have ha1 : 0 ≤ star x ⬝ᵥ ((((1 - t : ℝ) : ℂ) • ρ) *ᵥ x) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 x
      have ha2 : 0 < star x ⬝ᵥ ((((t / (Fintype.card (α × β) : ℝ) : ℝ) : ℂ) •
          (1 : Matrix (α × β) (α × β) ℂ)) *ᵥ x) :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp h2).2 hx
      exact add_pos_of_nonneg_of_pos ha1 ha2
    have hft_tr : (f t).trace = 1 := by
      simp only [f, Matrix.trace_add, Matrix.trace_smul, hρ.2, Matrix.trace_one, smul_eq_mul,
        mul_one]
      have hne : (Fintype.card (α × β) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
      push_cast
      field_simp [hne]
      ring
    exact subadditivity_posDef ⟨hft_psd.posSemidef, hft_tr⟩ hft_psd
  have hpR : ∀ t : ℝ, ptraceRight (f t) =
      ((1 - t : ℝ) : ℂ) • ptraceRight ρ + ((t / (Fintype.card α : ℝ) : ℝ) : ℂ) • 1 := by
    intro t
    ext i j
    simp only [f, ptraceRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Prod.mk.injEq, and_true]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hdab]
      push_cast
      field_simp [ne_of_gt hda, ne_of_gt hdb]
    · simp [hij]
  have hpL : ∀ t : ℝ, ptraceLeft (f t) =
      ((1 - t : ℝ) : ℂ) • ptraceLeft ρ + ((t / (Fintype.card β : ℝ) : ℝ) : ℂ) • 1 := by
    intro t
    ext i j
    simp only [f, ptraceLeft, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Prod.mk.injEq, true_and]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hdab]
      push_cast
      field_simp [ne_of_gt hda, ne_of_gt hdb]
    · simp [hij]
  have hρR : IsDensity (ptraceRight ρ) :=
    ⟨ptraceRight_posSemidef hρ.1, by rw [trace_ptraceRight, hρ.2]⟩
  have hρL : IsDensity (ptraceLeft ρ) :=
    ⟨ptraceLeft_posSemidef hρ.1, by rw [trace_ptraceLeft, hρ.2]⟩
  have htend_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  have hcont_mix : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {σ : Matrix ι ι ℂ} (hσ : IsDensity σ),
      Continuous (fun t : ℝ =>
        (∑ k : ι, Real.negMulLog ((1 - t) * hσ.1.isHermitian.eigenvalues k +
          t / (Fintype.card ι : ℝ))) / Real.log 2) := by
    intro ι _ _ _ σ hσ
    refine Continuous.div_const (continuous_finsetSum _ fun k _ => ?_) _
    exact Real.continuous_negMulLog.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.div_const _))
  have hlim1 : Tendsto (fun n : ℕ => entropy (f (((n : ℝ) + 2)⁻¹))) atTop (𝓝 (entropy ρ)) := by
    have h0 : (∑ k : α × β, Real.negMulLog ((1 - 0) * hρ.1.isHermitian.eigenvalues k +
        0 / (Fintype.card (α × β) : ℝ))) / Real.log 2 = entropy ρ := by
      simp [entropy_eq_sum_eigenvalues hρ.1.isHermitian]
    simp_rw [show ∀ t, entropy (f t) = _ from fun t => entropy_mix_id hρ]
    rw [← h0]
    exact ((hcont_mix hρ).tendsto 0).comp htend_seq
  have hlim2 : Tendsto (fun n : ℕ => entropy (ptraceRight (f (((n : ℝ) + 2)⁻¹))) +
      entropy (ptraceLeft (f (((n : ℝ) + 2)⁻¹)))) atTop
      (𝓝 (entropy (ptraceRight ρ) + entropy (ptraceLeft ρ))) := by
    have hlimR : Tendsto (fun n : ℕ => entropy (ptraceRight (f (((n : ℝ) + 2)⁻¹)))) atTop
        (𝓝 (entropy (ptraceRight ρ))) := by
      have h0 : (∑ k : α, Real.negMulLog ((1 - 0) * hρR.1.isHermitian.eigenvalues k +
          0 / (Fintype.card α : ℝ))) / Real.log 2 = entropy (ptraceRight ρ) := by
        simp [entropy_eq_sum_eigenvalues hρR.1.isHermitian]
      simp_rw [hpR, show ∀ t, entropy _ = _ from fun t => entropy_mix_id hρR]
      rw [← h0]
      exact ((hcont_mix hρR).tendsto 0).comp htend_seq
    have hlimL : Tendsto (fun n : ℕ => entropy (ptraceLeft (f (((n : ℝ) + 2)⁻¹)))) atTop
        (𝓝 (entropy (ptraceLeft ρ))) := by
      have h0 : (∑ k : β, Real.negMulLog ((1 - 0) * hρL.1.isHermitian.eigenvalues k +
          0 / (Fintype.card β : ℝ))) / Real.log 2 = entropy (ptraceLeft ρ) := by
        simp [entropy_eq_sum_eigenvalues hρL.1.isHermitian]
      simp_rw [hpL, show ∀ t, entropy _ = _ from fun t => entropy_mix_id hρL]
      rw [← h0]
      exact ((hcont_mix hρL).tendsto 0).comp htend_seq
    exact hlimR.add hlimL
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n => ?_)
  have hn0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
  have hn1 : ((n : ℝ) + 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hbound _ hn0 hn1

/-! ## Section 3: Subset reduced states and erasure channel block decomposition -/

private def splitEquiv {N : ℕ} (S : Finset (Fin N)) :
    (Fin N → Fin 2) ≃ ({i : Fin N // i ∈ S} → Fin 2) × ({i : Fin N // i ∉ S} → Fin 2) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv x := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [i.2]

private def reducedState {N : ℕ} (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (S : Finset (Fin N)) :
    Matrix ({i : Fin N // i ∈ S} → Fin 2) ({i : Fin N // i ∈ S} → Fin 2) ℂ :=
  ptraceRight (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ)

private lemma reducedState_isDensity {N : ℕ} {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hρ : IsDensity ρ) (S : Finset (Fin N)) :
    IsDensity (reducedState ρ S) := by
  have hre : IsDensity (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext p q
        have := congr_fun (congr_fun hρ.1.isHermitian.eq ((splitEquiv S).symm p))
          ((splitEquiv S).symm q)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
      · have hdot : star x ⬝ᵥ (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ *ᵥ x) =
            star (x ∘ splitEquiv S) ⬝ᵥ (ρ *ᵥ (x ∘ splitEquiv S)) := by
          simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Pi.star_apply, Function.comp_apply]
          rw [← (splitEquiv S).sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← (splitEquiv S).sum_comp]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hdot]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 _
    · rw [← hρ.2]
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (splitEquiv S).symm.sum_comp (fun i => ρ i i)
  unfold reducedState
  exact ⟨ptraceRight_posSemidef hre.1, by rw [trace_ptraceRight, hre.2]⟩

private lemma entropy_reducedState_compl_eq_ptraceLeft {N : ℕ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : IsDensity ρ) (S : Finset (Fin N)) :
    entropy (reducedState ρ Sᶜ) =
      entropy (ptraceLeft (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ)) := by
  let e : ({i : Fin N // i ∈ Sᶜ} → Fin 2) ≃ ({i : Fin N // i ∉ S} → Fin 2) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun i => Finset.mem_compl) (Equiv.refl _)
  have h1 : Matrix.reindex e e (reducedState ρ Sᶜ) =
      ptraceLeft (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ) := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedState, ptraceRight, ptraceLeft,
      splitEquiv, Equiv.coe_fn_symm_mk]
    let e2 : ({i : Fin N // i ∉ Sᶜ} → Fin 2) ≃ ({i : Fin N // i ∈ S} → Fin 2) :=
      Equiv.arrowCongr (Equiv.subtypeEquivRight fun i => by simp) (Equiv.refl _)
    rw [← e2.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    · funext i
      by_cases hi : i ∈ S
      · have hni : i ∉ Sᶜ := by simp [hi]
        simp [hi, hni, e2, Equiv.subtypeEquivRight_apply]
      · have hmi : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [hi, hmi, e, Equiv.subtypeEquivRight_apply]
    · funext i
      by_cases hi : i ∈ S
      · have hni : i ∉ Sᶜ := by simp [hi]
        simp [hi, hni, e2, Equiv.subtypeEquivRight_apply]
      · have hmi : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [hi, hmi, e, Equiv.subtypeEquivRight_apply]
  rw [← h1, entropy_reindex e (reducedState_isDensity hρ Sᶜ).1.isHermitian]

private lemma entropy_reducedState_subadd {N : ℕ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : IsDensity ρ)
    {U S : Finset (Fin N)} (hUS : U ⊆ S) :
    entropy (reducedState ρ S) ≤ entropy (reducedState ρ U) + (S.card - U.card : ℝ) := by
  let e : ({i : Fin N // i ∈ S} → Fin 2) ≃
      ({i : Fin N // i ∈ U} → Fin 2) × ({i : Fin N // i ∈ S \ U} → Fin 2) :=
    { toFun := fun x => (fun i => x ⟨i.1, hUS i.2⟩, fun i => x ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
      invFun := fun p i =>
        if hi : i.1 ∈ U then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      left_inv := fun x => by ext ⟨i, hi⟩; by_cases h : i ∈ U <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [(Finset.mem_sdiff.mp hi).2] }
  let σ := Matrix.reindex e e (reducedState ρ S)
  have hS := reducedState_isDensity hρ S
  have hσ : IsDensity σ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext p q
        have := congr_fun (congr_fun hS.1.isHermitian.eq (e.symm p)) (e.symm q)
        simpa [σ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
      · have hdot : star x ⬝ᵥ (σ *ᵥ x) =
            star (x ∘ e) ⬝ᵥ (reducedState ρ S *ᵥ (x ∘ e)) := by
          simp only [σ, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Pi.star_apply, Function.comp_apply]
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hdot]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.1).2 _
    · rw [← hS.2]
      simp only [σ, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp (fun i => reducedState ρ S i i)
  have hsub := subadditivity hσ
  have hσ_ent : entropy σ = entropy (reducedState ρ S) := entropy_reindex e hS.1.isHermitian
  have hσ_R : ptraceRight σ = reducedState ρ U := by
    ext x y
    simp only [σ, ptraceRight, Matrix.reindex_apply, Matrix.submatrix_apply, reducedState,
      splitEquiv, Equiv.coe_fn_symm_mk]
    let e' : ({i : Fin N // i ∈ S \ U} → Fin 2) × ({i : Fin N // i ∉ S} → Fin 2) ≃
        ({i : Fin N // i ∉ U} → Fin 2) :=
      { toFun := fun p i =>
          if hi : i.1 ∈ S then p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨hi, i.2⟩⟩
          else p.2 ⟨i.1, hi⟩
        invFun := fun z =>
          (fun i => z ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩, fun i => z ⟨i.1, fun h => i.2 (hUS h)⟩)
        left_inv := fun ⟨p₁, p₂⟩ => by
          ext ⟨i, hi⟩
          · simp [(Finset.mem_sdiff.mp hi).1]
          · simp [hi]
        right_inv := fun z => by
          ext ⟨i, hi⟩
          by_cases h : i ∈ S <;> simp [h] }
    rw [← Fintype.sum_prod_type', ← e'.sum_comp]
    refine Finset.sum_congr rfl fun ⟨z₁, z₂⟩ _ => ?_
    congr 1
    · funext i
      by_cases hiU : i ∈ U
      · have hiS : i ∈ S := hUS hiU
        simp [hiS, hiU, e]
      · by_cases hiS : i ∈ S <;> simp [hiS, hiU, e, e']
    · funext i
      by_cases hiU : i ∈ U
      · have hiS : i ∈ S := hUS hiU
        simp [hiS, hiU, e]
      · by_cases hiS : i ∈ S <;> simp [hiS, hiU, e, e']
  have hσ_L_bound : entropy (ptraceLeft σ) ≤ (S.card - U.card : ℝ) := by
    have hL : IsDensity (ptraceLeft σ) := ⟨ptraceLeft_posSemidef hσ.1, by rw [trace_ptraceLeft, hσ.2]⟩
    have hle := entropy_le_logb_card hL
    have hcard : Fintype.card ({i : Fin N // i ∈ S \ U} → Fin 2) = 2 ^ (S \ U).card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one, Finset.card_sdiff_of_subset hUS, Nat.cast_sub (Finset.card_le_card hUS)] at hle
    exact hle
  rw [hσ_ent, hσ_R] at hsub
  linarith

private lemma erasureChannel_single (p : ℝ) (a b : Fin 2) (u v : Fin 3) :
    erasureChannel p (Matrix.single a b 1) u v =
      if u = 2 ∧ v = 2 then (if a = b then (p : ℂ) else 0)
      else if (u : ℕ) = (a : ℕ) ∧ (v : ℕ) = (b : ℕ) then ((1 - p : ℝ) : ℂ)
      else 0 := by
  simp only [erasureChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, erasureEmbed, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.trace, Matrix.diag, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp

private lemma tensorPow_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (N : Op a b) (X : Matrix (Fin n → a) (Fin n → a) ℂ)
    (u v : Fin n → b) :
    tensorPow n N X u v =
      ∑ x : Fin n → a, ∑ y : Fin n → a,
        X x y * ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u i) (v i) := by
  let M : (Fin n → a) → (Fin n → a) → Matrix (Fin n → b) (Fin n → b) ℂ :=
    fun x y u' v' => ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u' i) (v' i)
  have h : tensorPow n N X = ∑ x : Fin n → a, ∑ y : Fin n → a, X x y • M x y := rfl
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private lemma trace_tensorPow_erasureChannel {N : ℕ} (p : ℝ)
    (X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (tensorPow N (erasureChannel p) X).trace = X.trace := by
  have h1 : ∀ a b : Fin 2, (erasureChannel p (Matrix.single a b 1)).trace =
      if a = b then 1 else 0 := by
    intro a b
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, erasureChannel_single]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  simp only [Matrix.trace, Matrix.diag, tensorPow_apply]
  rw [Finset.sum_comm]
  trans ∑ x : Fin N → Fin 2, ∑ y : Fin N → Fin 2,
      X x y * ∑ u : Fin N → Fin 3, ∏ i : Fin N, erasureChannel p (Matrix.single (x i) (y i) 1) (u i) (u i)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have hprod : ∀ x y : Fin N → Fin 2,
      ∑ u : Fin N → Fin 3,
        ∏ i : Fin N, erasureChannel p (Matrix.single (x i) (y i) 1) (u i) (u i) =
      if x = y then 1 else 0 := by
    intro x y
    rw [← Fintype.prod_sum (fun i u => erasureChannel p (Matrix.single (x i) (y i) 1) u u)]
    have hfac : ∀ i : Fin N,
        ∑ u : Fin 3, erasureChannel p (Matrix.single (x i) (y i) 1) u u =
          if x i = y i then 1 else 0 := fun i => h1 (x i) (y i)
    simp_rw [hfac]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hex : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
      rcases hex with ⟨i, hi⟩
      rw [if_neg hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def embedBlock {N : ℕ} (S : Finset (Fin N)) (x : {i : Fin N // i ∈ S} → Fin 2) :
    Fin N → Fin 3 :=
  fun i => if hi : i ∈ S then ⟨(x ⟨i, hi⟩ : ℕ), by omega⟩ else 2

private lemma embedBlock_inj {N : ℕ} (S : Finset (Fin N)) :
    Function.Injective (embedBlock S) := by
  intro x y h
  funext ⟨i, hi⟩
  have := congr_fun h i
  simp only [embedBlock, hi, ↓reduceDIte, Fin.mk.injEq] at this
  exact Fin.ext this

private lemma embedBlock_disjoint {N : ℕ} {S T : Finset (Fin N)} (hST : S ≠ T)
    (x : {i : Fin N // i ∈ S} → Fin 2) (y : {i : Fin N // i ∈ T} → Fin 2) :
    embedBlock S x ≠ embedBlock T y := by
  intro h
  apply hST
  ext i
  have hi := congr_fun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [embedBlock, hS, hT] at hi ⊢
  · have := (x ⟨i, hS⟩).isLt
    have := congr_arg Fin.val hi
    simp at this; omega
  · have := (y ⟨i, hT⟩).isLt
    have := congr_arg Fin.val hi
    simp at this; omega

private def blockIso {N : ℕ} (S : Finset (Fin N)) :
    Matrix (Fin N → Fin 3) ({i : Fin N // i ∈ S} → Fin 2) ℂ :=
  fun u x => if u = embedBlock S x then 1 else 0

private lemma blockIso_orthonormal {N : ℕ} (S T : Finset (Fin N)) :
    (blockIso S)ᴴ * blockIso T =
      if h : S = T then h ▸ (1 : Matrix ({i : Fin N // i ∈ S} → Fin 2)
        ({i : Fin N // i ∈ S} → Fin 2) ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceDIte]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy, if_neg (fun h => hxy (embedBlock_inj S h))]
  · simp only [hST, ↓reduceDIte]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso, Matrix.zero_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact if_neg (embedBlock_disjoint hST x y)

private lemma tensorPow_erasureChannel_block_eq {N : ℕ} (p : ℝ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    tensorPow N (erasureChannel p) ρ =
      ∑ S : Finset (Fin N),
        ((p ^ (N - S.card) * (1 - p) ^ S.card : ℝ) : ℂ) •
          (blockIso S * reducedState ρ S * (blockIso S)ᴴ) := by
  ext u v
  let S_u : Finset (Fin N) := Finset.univ.filter (fun i => u i ≠ 2)
  let S_v : Finset (Fin N) := Finset.univ.filter (fun i => v i ≠ 2)
  let x_u : {i : Fin N // i ∈ S_u} → Fin 2 := fun i =>
    ⟨(u i.1 : ℕ), by have := (Finset.mem_filter.mp i.2).2; have := (u i.1).isLt; omega⟩
  have hu_eq : u = embedBlock S_u x_u := by
    ext i
    by_cases hi : u i = 2
    · have hni : i ∉ S_u := by simp [S_u, hi]
      simp [embedBlock, hni, hi]
    · have hmi : i ∈ S_u := by simp [S_u, hi]
      simp [embedBlock, hmi, x_u]
  have hRHS : (∑ S : Finset (Fin N),
        ((p ^ (N - S.card) * (1 - p) ^ S.card : ℝ) : ℂ) •
          (blockIso S * reducedState ρ S * (blockIso S)ᴴ)) u v =
      if h : S_u = S_v then
        ((p ^ (N - S_u.card) * (1 - p) ^ S_u.card : ℝ) : ℂ) *
          reducedState ρ S_u x_u
            (fun i => ⟨(v i.1 : ℕ), by
              have hmv : i.1 ∈ S_v := h ▸ i.2
              have hne : v i.1 ≠ 2 := (Finset.mem_filter.mp hmv).2
              have hlt := (v i.1).isLt; omega⟩)
      else 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single S_u]
    · by_cases h : S_u = S_v
      · simp only [h, ↓reduceDIte]
        let x_v : {i : Fin N // i ∈ S_u} → Fin 2 := fun i =>
          ⟨(v i.1 : ℕ), by
            have hmv : i.1 ∈ S_v := h ▸ i.2
            have := (Finset.mem_filter.mp hmv).2; have := (v i.1).isLt; omega⟩
        have hv_eq : v = embedBlock S_u x_v := by
          ext i
          by_cases hi : v i = 2
          · have hni : i ∉ S_u := by rw [h]; simp [S_v, hi]
            simp [embedBlock, hni, hi]
          · have hmi : i ∈ S_u := by rw [h]; simp [S_v, hi]
            simp [embedBlock, hmi, x_v]
        congr 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso, apply_ite star,
          star_one, star_zero]
        rw [Finset.sum_eq_single x_v]
        · rw [Finset.sum_eq_single x_u]
          · rw [if_pos hu_eq, if_pos hv_eq, one_mul, mul_one]
          · intro a _ ha
            have : u ≠ embedBlock S_u a := by
              rw [hu_eq]; exact fun he => ha (embedBlock_inj S_u he.symm)
            rw [if_neg this, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ x_u) h0
        · intro b _ hb
          have : v ≠ embedBlock S_u b := by
            rw [hv_eq]; exact fun he => hb (embedBlock_inj S_u he.symm)
          rw [if_neg this, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ x_v) h0
      · simp only [h, ↓reduceDIte]
        have hnone : ∀ b : {i : Fin N // i ∈ S_u} → Fin 2, v ≠ embedBlock S_u b := by
          intro b hvb
          apply h
          ext i
          simp only [S_u, S_v, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hvb]
          by_cases hi : i ∈ S_u
          · simp only [embedBlock, hi, ↓reduceDIte]
            have hlt := (b ⟨i, hi⟩).isLt
            have h1 : u i ≠ 2 := (Finset.mem_filter.mp hi).2
            constructor
            · intro _; intro heq; have := congr_arg Fin.val heq; simp at this; omega
            · intro _; exact h1
          · simp only [embedBlock, hi, ↓reduceDIte, ne_eq, not_true_eq_false, iff_false, not_not]
            simpa [S_u] using hi
        have hzero : (blockIso S_u * reducedState ρ S_u * (blockIso S_u)ᴴ) u v = 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso, apply_ite star,
            star_one, star_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [if_neg (hnone b), mul_zero]
        rw [hzero, mul_zero]
    · intro S _ hS
      have hzero : (blockIso S * reducedState ρ S * (blockIso S)ᴴ) u v = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hinner : ∑ a, (if u = embedBlock S a then (1 : ℂ) else 0) * reducedState ρ S a b = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hu_eq, if_neg (embedBlock_disjoint (Ne.symm hS) x_u a), zero_mul]
        rw [hinner, zero_mul]
      rw [hzero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ S_u) h0
  rw [hRHS, tensorPow_apply]
  simp only [erasureChannel_single]
  by_cases hS : S_u = S_v
  · simp only [hS, ↓reduceDIte, reducedState, ptraceRight, Matrix.reindex_apply,
      Matrix.submatrix_apply, splitEquiv, Equiv.coe_fn_symm_mk]
    let x_v : {i : Fin N // i ∈ S_u} → Fin 2 := fun i =>
      ⟨(v i.1 : ℕ), by
        have hmv : i.1 ∈ S_v := hS ▸ i.2
        have := (Finset.mem_filter.mp hmv).2; have := (v i.1).isLt; omega⟩
    have hprod_eval : ∀ x y : Fin N → Fin 2,
        (∏ i : Fin N,
          if u i = 2 ∧ v i = 2 then (if x i = y i then (p : ℂ) else 0)
          else if (u i : ℕ) = (x i : ℕ) ∧ (v i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
          else 0) =
        if (∀ i : Fin N, if hi : i ∈ S_u then x i = x_u ⟨i, hi⟩ ∧ y i = x_v ⟨i, hi⟩
            else x i = y i) then
          ((p ^ (N - S_u.card) * (1 - p) ^ S_u.card : ℝ) : ℂ)
        else 0 := by
      intro x y
      by_cases hcond : ∀ i : Fin N, if hi : i ∈ S_u then x i = x_u ⟨i, hi⟩ ∧ y i = x_v ⟨i, hi⟩
          else x i = y i
      · rw [if_pos hcond]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S_u)]
        have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S_u),
            (if u i = 2 ∧ v i = 2 then (if x i = y i then (p : ℂ) else 0)
             else if (u i : ℕ) = (x i : ℕ) ∧ (v i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
             else 0) = ((1 - p : ℝ) : ℂ) ^ S_u.card := by
          have hfeq : Finset.univ.filter (· ∈ S_u) = S_u := by ext i; simp
          rw [hfeq]
          calc ∏ i ∈ S_u, _ = ∏ _i ∈ S_u, ((1 - p : ℝ) : ℂ) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hu2 : u i ≠ 2 := (Finset.mem_filter.mp hi).2
                have hci := hcond i
                simp only [hi, ↓reduceDIte] at hci
                have hux : (u i : ℕ) = (x i : ℕ) := by rw [hci.1]
                have hvy : (v i : ℕ) = (y i : ℕ) := by rw [hci.2]
                rw [if_neg (by tauto), if_pos ⟨hux, hvy⟩]
            _ = ((1 - p : ℝ) : ℂ) ^ S_u.card := Finset.prod_const _
        have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S_u),
            (if u i = 2 ∧ v i = 2 then (if x i = y i then (p : ℂ) else 0)
             else if (u i : ℕ) = (x i : ℕ) ∧ (v i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
             else 0) = (p : ℂ) ^ (N - S_u.card) := by
          have hfeq : Finset.univ.filter (fun i => i ∉ S_u) = S_uᶜ := by ext i; simp
          rw [hfeq]
          calc ∏ i ∈ S_uᶜ, _ = ∏ _i ∈ S_uᶜ, (p : ℂ) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hni : i ∉ S_u := Finset.mem_compl.mp hi
                have hu2 : u i = 2 := by simpa [S_u] using hni
                have hv2 : v i = 2 := by rw [hS] at hni; simpa [S_v] using hni
                have hci := hcond i
                simp only [hni, ↓reduceDIte] at hci
                rw [if_pos ⟨hu2, hv2⟩, if_pos hci]
            _ = (p : ℂ) ^ S_uᶜ.card := Finset.prod_const _
            _ = (p : ℂ) ^ (N - S_u.card) := by rw [Finset.card_compl, Fintype.card_fin]
        rw [h1, h2]
        push_cast; ring
      · rw [if_neg hcond]
        push Not at hcond
        rcases hcond with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases hmi : i ∈ S_u
        · simp only [hmi, ↓reduceDIte] at hi
          have hu2 : u i ≠ 2 := (Finset.mem_filter.mp hmi).2
          rw [if_neg (by tauto), if_neg]
          intro ⟨hux, hvy⟩
          exact hi ⟨Fin.ext hux.symm, Fin.ext hvy.symm⟩
        · simp only [hmi, ↓reduceDIte] at hi
          have hu2 : u i = 2 := by simpa [S_u] using hmi
          have hv2 : v i = 2 := by rw [hS] at hmi; simpa [S_v] using hmi
          rw [if_pos ⟨hu2, hv2⟩, if_neg hi]
    simp_rw [hprod_eval, mul_ite, mul_zero]
    rw [← (splitEquiv S_u).symm.sum_comp]
    simp_rw [← (splitEquiv S_u).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x_u]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single x_v]
      · rw [Finset.sum_eq_single w]
        · rw [if_pos]
          · simp only [← hS, splitEquiv, Equiv.coe_fn_symm_mk, x_v]; ring
          · intro i; by_cases hi : i ∈ S_u <;> simp [hi, splitEquiv]
        · intro w' _ hww'
          rw [if_neg]
          intro hcond
          apply hww'
          funext ⟨i, hni⟩
          have := hcond i
          simp only [hni, ↓reduceDIte, splitEquiv, Equiv.coe_fn_symm_mk] at this
          exact this.symm
        · intro h0; exact absurd (Finset.mem_univ w) h0
      · intro b _ hb
        refine Finset.sum_eq_zero fun w' _ => ?_
        rw [if_neg]
        intro hcond
        apply hb
        funext ⟨i, hi⟩
        have := hcond i
        simp only [hi, ↓reduceDIte, splitEquiv, Equiv.coe_fn_symm_mk] at this
        exact this.2
      · intro h0; exact absurd (Finset.mem_univ x_v) h0
    · intro a _ ha
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun w' _ => ?_
      rw [if_neg]
      intro hcond
      apply ha
      funext ⟨i, hi⟩
      have := hcond i
      simp only [hi, ↓reduceDIte, splitEquiv, Equiv.coe_fn_symm_mk] at this
      exact this.1
    · intro h0; exact absurd (Finset.mem_univ x_u) h0
  · rw [dif_neg hS]
    have hex : ∃ i : Fin N, (u i = 2 ∧ v i ≠ 2) ∨ (u i ≠ 2 ∧ v i = 2) := by
      by_contra hall
      push Not at hall
      apply hS
      ext i
      simp only [S_u, S_v, Finset.mem_filter, Finset.mem_univ, true_and]
      have ⟨h1, h2⟩ := hall i
      tauto
    rcases hex with ⟨i, ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩⟩
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hzero : ∏ j : Fin N,
          (if u j = 2 ∧ v j = 2 then (if x j = y j then (p : ℂ) else 0)
           else if (u j : ℕ) = (x j : ℕ) ∧ (v j : ℕ) = (y j : ℕ) then ((1 - p : ℝ) : ℂ)
           else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [if_neg (by tauto), if_neg]
        intro ⟨hux, _⟩
        rw [hu2] at hux
        have := (x i).isLt; simp at hux; omega
      rw [hzero, mul_zero]
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hzero : ∏ j : Fin N,
          (if u j = 2 ∧ v j = 2 then (if x j = y j then (p : ℂ) else 0)
           else if (u j : ℕ) = (x j : ℕ) ∧ (v j : ℕ) = (y j : ℕ) then ((1 - p : ℝ) : ℂ)
           else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [if_neg (by tauto), if_neg]
        intro ⟨_, hvy⟩
        rw [hv2] at hvy
        have := (y i).isLt; simp at hvy; omega
      rw [hzero, mul_zero]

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
        congr 1
        norm_cast
        exact Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg k)
      · intro l _ hlk
        rw [eigenvector_orthonormal hH l k, if_neg hlk, zero_smul, smul_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    exact (spectral_sum hH).symm
  ext i j
  have hij := congr_fun (congr_fun hsq i) j
  rw [Matrix.mul_apply] at hij
  simpa [ptraceLeft, purificationProj, purification, vecMulVec_apply,
    Matrix.conjTranspose_apply, Pi.star_apply] using hij

private def blockIsoRef {N : ℕ} (S : Finset (Fin N)) :
    Matrix ((Fin N → Fin 2) × (Fin N → Fin 3))
      ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = embedBlock S q.2 then 1 else 0

private lemma blockIsoRef_orthonormal {N : ℕ} (S T : Finset (Fin N)) :
    (blockIsoRef S)ᴴ * blockIsoRef T =
      if h : S = T then h ▸ (1 : Matrix ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2))
        ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceDIte]
    ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIsoRef, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single (embedBlock S x₁)]
      · simp only [true_and, ↓reduceIte, Prod.mk.injEq]
        by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂
        · subst hr; subst hx; simp
        · subst hr; rw [if_neg (by intro he; exact hx (embedBlock_inj S he.2)),
            if_neg (by intro he; exact hx he.2)]
        · subst hx; simp [hr]
        · simp [hr, hx]
      · intro u _ hu; simp [hu]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro r _ hr
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hr]
    · intro h0; exact absurd (Finset.mem_univ r₁) h0
  · simp only [hST, ↓reduceDIte]
    ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIsoRef, Matrix.zero_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.2.symm.trans h2.2) (embedBlock_disjoint hST x₁ x₂)
    · rfl
    · rfl

private noncomputable def refReducedState {N : ℕ} (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (S : Finset (Fin N)) :
    Matrix ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2))
      ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) ℂ :=
  let e : (Fin N → Fin 2) × (Fin N → Fin 2) ≃
      ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) × ({i : Fin N // i ∉ S} → Fin 2) :=
    (Equiv.prodCongr (Equiv.refl _) (splitEquiv S)).trans (Equiv.prodAssoc _ _ _).symm
  ptraceRight (Matrix.reindex e e (purificationProj ρ))

private lemma refReducedState_isDensity_and_entropy {N : ℕ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : IsDensity ρ) (S : Finset (Fin N)) :
    IsDensity (refReducedState ρ S) ∧
      entropy (refReducedState ρ S) = entropy (reducedState ρ Sᶜ) := by
  let e : (Fin N → Fin 2) × (Fin N → Fin 2) ≃
      ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) × ({i : Fin N // i ∉ S} → Fin 2) :=
    (Equiv.prodCongr (Equiv.refl _) (splitEquiv S)).trans (Equiv.prodAssoc _ _ _).symm
  let ψ : ((Fin N → Fin 2) × ({i : Fin N // i ∈ S} → Fin 2)) × ({i : Fin N // i ∉ S} → Fin 2) → ℂ :=
    fun p => purification ρ (e.symm p)
  have hproj : Matrix.reindex e e (purificationProj ρ) = proj ψ := by
    ext p q
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, purificationProj, proj, vecMulVec_apply,
      Pi.star_apply, ψ]
  have htr : (proj ψ).trace = 1 := by
    rw [← hproj]
    have htr1 : (Matrix.reindex e e (purificationProj ρ)).trace = (purificationProj ρ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp (fun p => purificationProj ρ p p)
    rw [htr1, ← trace_ptraceLeft, ptraceLeft_purificationProj hρ, hρ.2]
  have hdens : IsDensity (refReducedState ρ S) := by
    change IsDensity (ptraceRight (Matrix.reindex e e (purificationProj ρ)))
    rw [hproj]
    exact ⟨ptraceRight_posSemidef (proj_posSemidef ψ), by rw [trace_ptraceRight, htr]⟩
  have hL : ptraceLeft (proj ψ) = ptraceLeft (Matrix.reindex (splitEquiv S) (splitEquiv S) ρ) := by
    ext x y
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, ψ, Matrix.reindex_apply,
      Matrix.submatrix_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hpt := congr_fun (congr_fun (ptraceLeft_purificationProj hρ)
      ((splitEquiv S).symm (z, x))) ((splitEquiv S).symm (z, y))
    simpa [ptraceLeft, purificationProj, vecMulVec_apply, Pi.star_apply, e] using hpt
  have hent : entropy (refReducedState ρ S) = entropy (reducedState ρ Sᶜ) := by
    change entropy (ptraceRight (Matrix.reindex e e (purificationProj ρ))) = _
    rw [hproj, ← entropy_ptraceLeft_eq_ptraceRight_proj ψ, hL,
      entropy_reducedState_compl_eq_ptraceLeft hρ S]
  exact ⟨hdens, hent⟩

private lemma idTensor_erasureChannel_block_eq {N : ℕ} (p : ℝ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    idTensor (Fin N → Fin 2) (tensorPow N (erasureChannel p)) (purificationProj ρ) =
      ∑ S : Finset (Fin N),
        ((p ^ (N - S.card) * (1 - p) ^ S.card : ℝ) : ℂ) •
          (blockIsoRef S * refReducedState ρ S * (blockIsoRef S)ᴴ) := by
  ext ⟨r₁, u⟩ ⟨r₂, v⟩
  simp only [idTensor]
  let M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun k l => purificationProj ρ (r₁, k) (r₂, l)
  have hblock := congr_fun (congr_fun (tensorPow_erasureChannel_block_eq p M) u) v
  change tensorPow N (erasureChannel p) M u v = _
  rw [hblock]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockIso, blockIsoRef, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single r₂]
  · refine Finset.sum_congr rfl fun x₂ _ => ?_
    simp only [true_and]
    congr 1
    rw [Finset.sum_eq_single r₁]
    · refine Finset.sum_congr rfl fun x₁ _ => ?_
      simp only [true_and]
      congr 1
    · intro r _ hr
      refine Finset.sum_eq_zero fun x₁ _ => ?_
      rw [if_neg (by intro h; exact hr h.1.symm), zero_mul]
    · intro h0; exact absurd (Finset.mem_univ r₁) h0
  · intro r _ hr
    refine Finset.sum_eq_zero fun x₂ _ => ?_
    rw [if_neg (by intro h; exact hr h.1.symm), mul_zero]
  · intro h0; exact absurd (Finset.mem_univ r₂) h0

private lemma coherentInfo_erasureChannel_formula {N : ℕ} {p : ℝ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : IsDensity ρ) :
    coherentInfo ρ (tensorPow N (erasureChannel p)) =
      ∑ S : Finset (Fin N),
        (p ^ (N - S.card) * (1 - p) ^ S.card) *
          (entropy (reducedState ρ S) - entropy (reducedState ρ Sᶜ)) := by
  have htr1 : (tensorPow N (erasureChannel p) ρ).trace = 1 := by
    rw [trace_tensorPow_erasureChannel, hρ.2]
  have htr2 : (idTensor (Fin N → Fin 2) (tensorPow N (erasureChannel p))
      (purificationProj ρ)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, idTensor, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin N → Fin 2,
        ∑ u : Fin N → Fin 3,
          tensorPow N (erasureChannel p) (fun k l => purificationProj ρ (r, k) (r, l)) u u =
        ∑ k : Fin N → Fin 2, purificationProj ρ (r, k) (r, k) := fun r =>
      trace_tensorPow_erasureChannel p (fun k l => purificationProj ρ (r, k) (r, l))
    simp_rw [hinner]
    have htot : ∑ r : Fin N → Fin 2, ∑ k : Fin N → Fin 2, purificationProj ρ (r, k) (r, k) =
        (ptraceLeft (purificationProj ρ)).trace := by
      simp [Matrix.trace, Matrix.diag, ptraceLeft]
      rw [Finset.sum_comm]
    rw [htot, ptraceLeft_purificationProj hρ, hρ.2]
  unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
  rw [htr1, htr2, inv_one, one_smul, one_smul]
  rw [tensorPow_erasureChannel_block_eq p ρ, idTensor_erasureChannel_block_eq p ρ]
  rw [entropy_block_diag _ (reducedState ρ) (reducedState_isDensity hρ) blockIso
    blockIso_orthonormal]
  rw [entropy_block_diag _ (refReducedState ρ)
    (fun S => (refReducedState_isDensity_and_entropy hρ S).1) blockIsoRef blockIsoRef_orthonormal]
  have hent_eq : ∀ S : Finset (Fin N),
      entropy (refReducedState ρ S) = entropy (reducedState ρ Sᶜ) := fun S =>
    (refReducedState_isDensity_and_entropy hρ S).2
  simp_rw [hent_eq]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-! ## Section 4: Combinatorial pairing bound and binomial identity -/

private lemma sum_level_bound {N : ℕ} {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hρ : IsDensity ρ) {k : ℕ} (hk : 2 * k ≤ N) :
    ∑ S ∈ Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N)),
        (entropy (reducedState ρ S) - entropy (reducedState ρ Sᶜ)) ≤
      (Nat.choose N k : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) := by
  let L : Finset (Finset (Fin N)) := Finset.powersetCard (N - k) Finset.univ
  let P : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (L ×ˢ L).filter (fun p => p.2ᶜ ⊆ p.1)
  have hstep : ∀ p ∈ P,
      entropy (reducedState ρ p.1) - entropy (reducedState ρ p.2ᶜ) ≤ (N : ℝ) - 2 * (k : ℝ) := by
    intro ⟨S, T⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hS : S.card = N - k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).1).2
    have hT : T.card = N - k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).2).2
    have hTc : Tᶜ.card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hT]; omega
    have hsub := entropy_reducedState_subadd hρ hp'.2
    rw [hS, hTc] at hsub
    have hcast : ((N - k : ℕ) : ℝ) - (k : ℝ) = (N : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ N)]; ring
    linarith
  have hsum_le : ∑ p ∈ P, (entropy (reducedState ρ p.1) - entropy (reducedState ρ p.2ᶜ)) ≤
      (P.card : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) := by
    calc ∑ p ∈ P, (entropy (reducedState ρ p.1) - entropy (reducedState ρ p.2ᶜ))
        ≤ ∑ _p ∈ P, ((N : ℝ) - 2 * (k : ℝ)) := Finset.sum_le_sum hstep
      _ = (P.card : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) := by simp; ring
  have hfib1 : ∀ S ∈ L, (L.filter (fun T => Tᶜ ⊆ S)).card = Nat.choose (N - k) k := by
    intro S hS
    have hScard : S.card = N - k := (Finset.mem_powersetCard.mp hS).2
    have hbij : (L.filter (fun T => Tᶜ ⊆ S)).card = (Finset.powersetCard k S).card := by
      refine Finset.card_bij (fun T _ => Tᶜ) ?_ ?_ ?_
      · intro T hT
        have hT' := Finset.mem_filter.mp hT
        have hTcard : T.card = N - k := (Finset.mem_powersetCard.mp hT'.1).2
        exact Finset.mem_powersetCard.mpr ⟨hT'.2, by
          rw [Finset.card_compl, Fintype.card_fin, hTcard]; omega⟩
      · intro T₁ _ T₂ _ h; exact compl_injective h
      · intro U hU
        have hU' := Finset.mem_powersetCard.mp hU
        refine ⟨Uᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          by simpa using hU'.1⟩, compl_compl U⟩
        rw [Finset.card_compl, Fintype.card_fin, hU'.2]
    rw [hbij, Finset.card_powersetCard, hScard]
  have hfib2 : ∀ T ∈ L, (L.filter (fun S => Tᶜ ⊆ S)).card = Nat.choose (N - k) k := by
    intro T hT
    have hTcard : T.card = N - k := (Finset.mem_powersetCard.mp hT).2
    have hTccard : Tᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hTcard]; omega
    have hbij : (L.filter (fun S => Tᶜ ⊆ S)).card = (Finset.powersetCard (N - 2 * k) T).card := by
      refine Finset.card_bij (fun S _ => S ∩ T) ?_ ?_ ?_
      · intro S hS
        have hS' := Finset.mem_filter.mp hS
        have hScard : S.card = N - k := (Finset.mem_powersetCard.mp hS'.1).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
        have hdisj : Disjoint (S ∩ T) Tᶜ :=
          Disjoint.mono_left Finset.inter_subset_right disjoint_compl_right
        have hunion : (S ∩ T) ∪ Tᶜ = S := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          constructor
          · rintro (⟨h1, _⟩ | h2)
            · exact h1
            · exact hS'.2 (Finset.mem_compl.mpr h2)
          · intro hiS; by_cases hiT : i ∈ T <;> tauto
        have hcard_u := Finset.card_union_of_disjoint hdisj
        rw [hunion, hScard, hTccard] at hcard_u
        omega
      · intro S₁ hS₁ S₂ hS₂ h
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        ext i
        by_cases hiT : i ∈ T
        · have hi := Finset.ext_iff.mp h i
          simpa [Finset.mem_inter, hiT] using hi
        · have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
          exact ⟨fun _ => h2 hiTc, fun _ => h1 hiTc⟩
      · intro W hW
        have hW' := Finset.mem_powersetCard.mp hW
        have hdisj : Disjoint W Tᶜ := Disjoint.mono_left hW'.1 disjoint_compl_right
        refine ⟨W ∪ Tᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hW'.2, hTccard]; omega
        · ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro ⟨h1 | h2, h3⟩
            · exact h1
            · exact absurd h3 h2
          · intro hiW; exact ⟨Or.inl hiW, hW'.1 hiW⟩
    rw [hbij, Finset.card_powersetCard, hTcard]
    have hsym : N - 2 * k = (N - k) - k := by omega
    rw [hsym, Nat.choose_symm (by omega : k ≤ N - k)]
  have hP_card : P.card = Nat.choose N k * Nat.choose (N - k) k := by
    have h1 : P.card = ∑ S ∈ L, (L.filter (fun T => Tᶜ ⊆ S)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [h1, Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul]
    have hLcard : L.card = Nat.choose N k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_symm (by omega : k ≤ N)]
    rw [hLcard]
  have hLHS1 : ∑ p ∈ P, entropy (reducedState ρ p.1) =
      (Nat.choose (N - k) k : ℝ) * ∑ S ∈ L, entropy (reducedState ρ S) := by
    simp only [P, Finset.sum_filter, Finset.sum_product]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_filter, Finset.sum_const (entropy (reducedState ρ S)), nsmul_eq_mul, hfib1 S hS]
  have hLHS2 : ∑ p ∈ P, entropy (reducedState ρ p.2ᶜ) =
      (Nat.choose (N - k) k : ℝ) * ∑ T ∈ L, entropy (reducedState ρ Tᶜ) := by
    simp only [P, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.sum_filter, Finset.sum_const (entropy (reducedState ρ Tᶜ)), nsmul_eq_mul, hfib2 T hT]
  rw [Finset.sum_sub_distrib, hLHS1, hLHS2, ← mul_sub, ← Finset.sum_sub_distrib, hP_card,
    Nat.cast_mul] at hsum_le
  have hpos : (0 : ℝ) < Nat.choose (N - k) k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  nlinarith

private lemma binomial_expected_diff {N : ℕ} (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ)) =
      (N : ℝ) * (1 - 2 * p) := by
  have h1 : ∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
    have h := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at h
    trans ∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (Nat.choose N m : ℝ)
    · refine Finset.sum_congr rfl fun k _ => by ring
    · exact h.symm
  have hchoose_mul : ∀ M k : ℕ, Nat.choose (M + 1) (k + 1) * (k + 1) = (M + 1) * Nat.choose M k := by
    intro M
    induction M with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
    | succ M ih =>
      intro k
      cases k with
      | zero => simp [Nat.choose_one_right]
      | succ k =>
        rw [Nat.choose_succ_succ (M + 1) (k + 1), add_mul, ih (k + 1)]
        have h2 := ih k
        have h3 : Nat.choose (M + 1) (k + 1) * (k + 2) =
            Nat.choose (M + 1) (k + 1) * (k + 1) + Nat.choose (M + 1) (k + 1) := by ring
        rw [h3, h2, Nat.choose_succ_succ M k]
        ring
  have h2 : ∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) = (N : ℝ) * p := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm : ∀ k ∈ Finset.range (M + 1),
          (Nat.choose (M + 1) (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (M + 1 - (k + 1)) *
            ((k + 1 : ℕ) : ℝ) =
          ((M + 1 : ℕ) : ℝ) * p * ((Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)) := by
        intro k _
        have hch : (Nat.choose (M + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((M + 1 : ℕ) : ℝ) * (Nat.choose M k : ℝ) := by
          exact_mod_cast hchoose_mul M k
        have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
        have hsub : M + 1 - (k + 1) = M - k := by omega
        rw [hsub, hpow]
        calc (Nat.choose (M + 1) (k + 1) : ℝ) * (p * p ^ k) * (1 - p) ^ (M - k) * ((k + 1 : ℕ) : ℝ)
            = ((Nat.choose (M + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (p * (p ^ k * (1 - p) ^ (M - k))) := by ring
          _ = (((M + 1 : ℕ) : ℝ) * (Nat.choose M k : ℝ)) *
                (p * (p ^ k * (1 - p) ^ (M - k))) := by rw [hch]
          _ = ((M + 1 : ℕ) : ℝ) * p * ((Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hM : ∑ k ∈ Finset.range (M + 1),
          (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k) = 1 := by
        have h := add_pow p (1 - p) M
        rw [add_sub_cancel, one_pow] at h
        trans ∑ m ∈ Finset.range (M + 1), p ^ m * (1 - p) ^ (M - m) * (Nat.choose M m : ℝ)
        · refine Finset.sum_congr rfl fun k _ => by ring
        · exact h.symm
      rw [hM, mul_one]
  have hsplit : ∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ)) =
      (N : ℝ) * (∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)) -
      2 * (∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, h1, h2]; ring

private lemma coherentInfo_erasureChannel_le {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : IsDensity ρ) :
    coherentInfo ρ (tensorPow N (erasureChannel p)) ≤ (N : ℝ) * (1 - 2 * p) := by
  rw [coherentInfo_erasureChannel_formula hρ]
  let A : ℕ → ℝ := fun k =>
    ∑ S ∈ Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N)),
      (entropy (reducedState ρ S) - entropy (reducedState ρ Sᶜ))
  have hgroup : ∑ S : Finset (Fin N),
      (p ^ (N - S.card) * (1 - p) ^ S.card) *
        (entropy (reducedState ρ S) - entropy (reducedState ρ Sᶜ)) =
      ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * A k := by
    have hpart : (Finset.univ : Finset (Finset (Fin N))) =
        (Finset.range (N + 1)).biUnion (fun k => Finset.powersetCard (N - k) Finset.univ) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      refine ⟨N - S.card, ?_, ?_⟩
      · have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      · have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        (fun k => Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N))) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      have h1 := (Finset.mem_powersetCard.mp hS₁).2
      have h2 := (Finset.mem_powersetCard.mp hS₂).2
      have hk1 : k₁ ≤ N := by simpa [Finset.mem_range] using hk₁
      have hk2 : k₂ ≤ N := by simpa [Finset.mem_range] using hk₂
      omega
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    simp only [A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSc : S.card = N - k := (Finset.mem_powersetCard.mp hS).2
    rw [hSc, Nat.sub_sub_self hkN]
  rw [hgroup]
  have hA_symm : ∀ k ≤ N, A (N - k) = -A k := by
    intro k hk
    simp only [A]
    have hbij : ∑ S ∈ Finset.powersetCard (N - (N - k)) (Finset.univ : Finset (Fin N)),
        (entropy (reducedState ρ S) - entropy (reducedState ρ Sᶜ)) =
        ∑ S ∈ Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N)),
        (entropy (reducedState ρ Sᶜ) - entropy (reducedState ρ S)) := by
      refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
      · intro S hS
        have hSc : S.card = k := by
          have := (Finset.mem_powersetCard.mp hS).2; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_compl, Fintype.card_fin, hSc]⟩
      · intro S₁ _ S₂ _ h; exact compl_injective h
      · intro T hT
        have hTc : T.card = N - k := (Finset.mem_powersetCard.mp hT).2
        refine ⟨Tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl T⟩
        rw [Finset.card_compl, Fintype.card_fin, hTc]
      · intro S _; rw [compl_compl]
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hdouble : 2 * ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * A k =
      ∑ k ∈ Finset.range (N + 1),
        (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) * A k := by
    have hrev : ∑ k ∈ Finset.range (N + 1), p ^ (N - k) * (1 - p) ^ k * A k =
        - ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * A k := by
      rw [← Finset.sum_range_reflect (fun k => p ^ (N - k) * (1 - p) ^ k * A k) (N + 1)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
      have hsub1 : N + 1 - 1 - k = N - k := by omega
      rw [hsub1, Nat.sub_sub_self hkN, hA_symm k hkN]
      ring
    have hsplit : ∑ k ∈ Finset.range (N + 1),
        (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) * A k =
        (∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * A k) -
        (∑ k ∈ Finset.range (N + 1), p ^ (N - k) * (1 - p) ^ k * A k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hrev]; ring
  have hterm_le : ∀ k ∈ Finset.range (N + 1),
      (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) * A k ≤
      (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) *
        ((Nat.choose N k : ℝ) * ((N : ℝ) - 2 * (k : ℝ))) := by
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    by_cases h2k : 2 * k ≤ N
    · have hcoeff : 0 ≤ p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k := by
        have hfac : p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k =
            (p * (1 - p)) ^ k * ((1 - p) ^ (N - 2 * k) - p ^ (N - 2 * k)) := by
          rw [mul_pow, mul_sub]
          have h1 : k + (N - 2 * k) = N - k := by omega
          have ha : p ^ k * (1 - p) ^ k * (1 - p) ^ (N - 2 * k) = p ^ k * (1 - p) ^ (N - k) := by
            rw [mul_assoc, ← pow_add, h1]
          have hb : p ^ k * (1 - p) ^ k * p ^ (N - 2 * k) = p ^ (N - k) * (1 - p) ^ k := by
            rw [mul_right_comm, ← pow_add, h1]
          rw [ha, hb]
        rw [hfac]
        refine mul_nonneg (pow_nonneg (mul_nonneg hp0 (by linarith)) k) ?_
        have hple : p ≤ 1 - p := by linarith
        linarith [pow_le_pow_left₀ hp0 hple (N - 2 * k)]
      exact mul_le_mul_of_nonneg_left (sum_level_bound hρ h2k) hcoeff
    · let j := N - k
      have hj : 2 * j ≤ N := by omega
      have hcoeff : p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k ≤ 0 := by
        have hfac : p ^ (N - k) * (1 - p) ^ k - p ^ k * (1 - p) ^ (N - k) =
            (p * (1 - p)) ^ j * ((1 - p) ^ (N - 2 * j) - p ^ (N - 2 * j)) := by
          rw [mul_pow, mul_sub]
          have h1 : j + (N - 2 * j) = k := by omega
          have h2 : N - k = j := rfl
          rw [h2]
          have ha : p ^ j * (1 - p) ^ j * (1 - p) ^ (N - 2 * j) = p ^ j * (1 - p) ^ k := by
            rw [mul_assoc, ← pow_add, h1]
          have hb : p ^ j * (1 - p) ^ j * p ^ (N - 2 * j) = p ^ k * (1 - p) ^ j := by
            rw [mul_right_comm, ← pow_add, h1]
          rw [ha, hb]
        have hge : 0 ≤ p ^ (N - k) * (1 - p) ^ k - p ^ k * (1 - p) ^ (N - k) := by
          rw [hfac]
          refine mul_nonneg (pow_nonneg (mul_nonneg hp0 (by linarith)) j) ?_
          linarith [pow_le_pow_left₀ hp0 (by linarith : p ≤ 1 - p) (N - 2 * j)]
        linarith
      have hAj : A j ≤ (Nat.choose N j : ℝ) * ((N : ℝ) - 2 * (j : ℝ)) :=
        sum_level_bound hρ hj
      have hAk : (Nat.choose N k : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) ≤ A k := by
        have hsym : A k = -A j := by
          have := hA_symm j (by omega : j ≤ N)
          have hnj : N - j = k := by omega
          rw [hnj] at this; exact this
        have hch : Nat.choose N j = Nat.choose N k := Nat.choose_symm hkN
        have hdiff : ((N : ℝ) - 2 * (j : ℝ)) = -((N : ℝ) - 2 * (k : ℝ)) := by
          simp only [j, Nat.cast_sub hkN]; ring
        rw [hsym]; rw [hch, hdiff] at hAj; linarith
      exact mul_le_mul_of_nonpos_left hAk hcoeff
  have hRHS_double : ∑ k ∈ Finset.range (N + 1),
      (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) *
        ((Nat.choose N k : ℝ) * ((N : ℝ) - 2 * (k : ℝ))) =
      2 * ((N : ℝ) * (1 - 2 * p)) := by
    have hsplit : ∑ k ∈ Finset.range (N + 1),
        (p ^ k * (1 - p) ^ (N - k) - p ^ (N - k) * (1 - p) ^ k) *
          ((Nat.choose N k : ℝ) * ((N : ℝ) - 2 * (k : ℝ))) =
        (∑ k ∈ Finset.range (N + 1),
          (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ))) -
        (∑ k ∈ Finset.range (N + 1),
          (Nat.choose N k : ℝ) * p ^ (N - k) * (1 - p) ^ k * ((N : ℝ) - 2 * (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hrev : ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * p ^ (N - k) * (1 - p) ^ k * ((N : ℝ) - 2 * (k : ℝ)) =
        -(∑ k ∈ Finset.range (N + 1),
          (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ))) := by
      rw [← Finset.sum_range_reflect (fun k =>
        (Nat.choose N k : ℝ) * p ^ (N - k) * (1 - p) ^ k * ((N : ℝ) - 2 * (k : ℝ))) (N + 1)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
      have hsub1 : N + 1 - 1 - k = N - k := by omega
      rw [hsub1, Nat.sub_sub_self hkN, Nat.choose_symm hkN, Nat.cast_sub hkN]
      ring
    rw [hsplit, hrev, binomial_expected_diff p]; ring
  have hsum := Finset.sum_le_sum hterm_le
  rw [← hdouble, hRHS_double] at hsum
  linarith

/-! ## Section 5: Maximally mixed input evaluation -/

private lemma maxMixed_isDensity (N : ℕ) :
    IsDensity (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by
  have hc : ((2 : ℂ) ^ N)⁻¹ = (((2 ^ N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact real_smul_posSemidef Matrix.PosSemidef.one (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp [smul_eq_mul]

private lemma reducedState_maxMixed {N : ℕ} (S : Finset (Fin N)) :
    reducedState (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) S =
      ((2 : ℂ) ^ S.card)⁻¹ • (1 : Matrix ({i : Fin N // i ∈ S} → Fin 2)
        ({i : Fin N // i ∈ S} → Fin 2) ℂ) := by
  ext x y
  simp only [reducedState, ptraceRight, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsplit : ∀ z : {i : Fin N // i ∉ S} → Fin 2,
      ((splitEquiv S).symm (x, z) = (splitEquiv S).symm (y, z)) ↔ x = y := fun z => by
    constructor
    · intro h
      have h' := congr_arg (splitEquiv S) h
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h'
      exact h'.1
    · intro h; rw [h]
  simp_rw [hsplit]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin]
    have hcard : (Finset.univ.filter (fun i : Fin N => i ∉ S)).card = N - S.card := by
      have : Finset.univ.filter (fun i : Fin N => i ∉ S) = Sᶜ := by ext i; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
    have hcard' : Fintype.card {i : Fin N // i ∉ S} = N - S.card := by
      rw [Fintype.card_subtype, hcard]
    rw [hcard']
    have hle : S.card ≤ N := by simpa [Fintype.card_fin] using S.card_le_univ
    have hpow : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - S.card) * (2 : ℂ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    push_cast
    rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  · simp [hxy]

private lemma entropy_maxMixed_type {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (hcard : Fintype.card ι = 2 ^ d) :
    entropy (((2 : ℂ) ^ d)⁻¹ • (1 : Matrix ι ι ℂ)) = (d : ℝ) := by
  let u : ι → ι → ℂ := fun k j => if j = k then 1 else 0
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    simp only [dotProduct, u, Pi.star_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM : ((2 : ℂ) ^ d)⁻¹ • (1 : Matrix ι ι ℂ) =
      ∑ k : ι, (((2 ^ d : ℝ)⁻¹ : ℝ) : ℂ) • proj (u k) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, proj, vecMulVec_apply,
      u, Pi.star_apply, apply_ite star, star_one, star_zero, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hM, entropy_of_orthonormal_expansion Finset.univ _ u hu]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Real.negMulLog,
    Real.log_inv, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h2d : ((2 : ℝ) ^ d) ≠ 0 := pow_ne_zero d two_ne_zero
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  field_simp [h2d, hlog2]

private lemma coherentInfo_maxMixed {N : ℕ} {p : ℝ} :
    coherentInfo (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
      (tensorPow N (erasureChannel p)) = (N : ℝ) * (1 - 2 * p) := by
  rw [coherentInfo_erasureChannel_formula (maxMixed_isDensity N)]
  have hterm : ∀ S : Finset (Fin N),
      entropy (reducedState (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) S) =
        (S.card : ℝ) := by
    intro S
    rw [reducedState_maxMixed S]
    exact entropy_maxMixed_type S.card (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe])
  simp_rw [hterm]
  have hgroup : ∑ S : Finset (Fin N),
      (p ^ (N - S.card) * (1 - p) ^ S.card) * ((S.card : ℝ) - (Sᶜ.card : ℝ)) =
      ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ)) := by
    have hpart : (Finset.univ : Finset (Finset (Fin N))) =
        (Finset.range (N + 1)).biUnion (fun k => Finset.powersetCard (N - k) Finset.univ) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      refine ⟨N - S.card, ?_, ?_⟩
      · have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      · have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        (fun k => Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N))) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      have h1 := (Finset.mem_powersetCard.mp hS₁).2
      have h2 := (Finset.mem_powersetCard.mp hS₂).2
      have hk1 : k₁ ≤ N := by simpa [Finset.mem_range] using hk₁
      have hk2 : k₂ ≤ N := by simpa [Finset.mem_range] using hk₂
      omega
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hconst : ∀ S ∈ Finset.powersetCard (N - k) (Finset.univ : Finset (Fin N)),
        (p ^ (N - S.card) * (1 - p) ^ S.card) * ((S.card : ℝ) - (Sᶜ.card : ℝ)) =
        p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) - 2 * (k : ℝ)) := by
      intro S hS
      have hSc : S.card = N - k := (Finset.mem_powersetCard.mp hS).2
      have hScc : Sᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
      rw [hSc, hScc, Nat.sub_sub_self hkN, Nat.cast_sub hkN]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.choose_symm hkN]
    ring
  rw [hgroup, binomial_expected_diff p]

private lemma capUnitaryN_erasureChannel_eq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    capUnitaryN (erasureChannel p) N = (N : ℝ) * (1 - 2 * p) := by
  unfold capUnitaryN
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨_, _, maxMixed_isDensity N, rfl⟩
    · rintro x ⟨ρ, hρ, rfl⟩
      exact coherentInfo_erasureChannel_le hp0 hp hρ
  · refine le_csSup ?_ ?_
    · refine ⟨(N : ℝ) * (1 - 2 * p), ?_⟩
      rintro x ⟨ρ, hρ, rfl⟩
      exact coherentInfo_erasureChannel_le hp0 hp hρ
    · exact ⟨_, maxMixed_isDensity N, coherentInfo_maxMixed.symm⟩

end Eq58Proof

theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    (∃ L : ℝ, Tendsto (fun N : ℕ => capUnitaryN (erasureChannel p) N / N) atTop (𝓝 L) ∧
      L ≤ 1 - 2 * p) ∧
    ∀ N : ℕ, 1 ≤ N →
      coherentInfo (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
        (tensorPow N (erasureChannel p)) = N * (1 - 2 * p) := by
  refine ⟨⟨1 - 2 * p, ?_, le_rfl⟩, fun N _ => Eq58Proof.coherentInfo_maxMixed⟩
  have hev : (fun N : ℕ => capUnitaryN (erasureChannel p) N / N) =ᶠ[atTop]
      (fun _ : ℕ => 1 - 2 * p) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [Eq58Proof.capUnitaryN_erasureChannel_eq hp0 hp, mul_div_cancel_left₀ _ hN0]
  exact tendsto_const_nhds.congr' hev.symm
