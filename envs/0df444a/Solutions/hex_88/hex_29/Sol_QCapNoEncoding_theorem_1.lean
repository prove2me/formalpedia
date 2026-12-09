-- Prove2me | solution 1 for QCapNoEncoding.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T18:03:23.234857+00:00
-- url     : https://prove2.me/submissions/96efe12f-a442-4fa8-8501-c6c67e8a5cd0

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Theorems.hex_11.hex_f9.Thm_QCapNoEncoding_lemma_2
import Theorems.hex_be.hex_fc.Thm_QCapNoEncoding_lemma_3

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Theorem1Proof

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

private lemma entropy_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : 0 ≤ entropy ρ := by
  have hH := hρ.1.isHermitian
  rw [entropy_eq_sum_eigenvalues hH]
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (le_of_lt (Real.log_pos one_lt_two))
  have hsum : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hle1 : hH.eigenvalues k ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hρ.1.eigenvalues_nonneg i) (Finset.mem_univ k)
  exact Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg k) hle1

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

private lemma entropy_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    entropy (U * ρ * Uᴴ) = entropy ρ := by
  let v : ι → ι → ℂ := fun k => U *ᵥ (hρ.eigenvectorBasis k).ofLp
  have hv_ortho : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (v k) ⬝ᵥ v l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (v k) ⬝ᵥ v l =
        star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ (hρ.eigenvectorBasis l).ofLp) := by
      simp only [v, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      trans ∑ x : ι, ∑ y : ι, ∑ z : ι,
          star ((hρ.eigenvectorBasis k).ofLp y) * star (U x y) * (U x z * (hρ.eigenvectorBasis l).ofLp z)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hdot, hU, Matrix.one_mulVec, eigenvector_orthonormal hρ k l]
  have hdecomp : U * ρ * Uᴴ = ∑ k ∈ Finset.univ, (hρ.eigenvalues k : ℂ) • proj (v k) := by
    conv_lhs => rw [spectral_sum hρ]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, proj, vecMulVec_apply, Matrix.conjTranspose_apply, v, mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  unfold entropy
  rw [hdecomp, cfc_of_orthonormal_expansion Finset.univ hρ.eigenvalues v hv_ortho
    Real.negMulLog Real.negMulLog_zero, Matrix.trace_sum]
  have htr : (∑ k : ι, ((Real.negMulLog (hρ.eigenvalues k) : ℂ) • proj (v k)).trace) =
      ∑ k : ι, (Real.negMulLog (hρ.eigenvalues k) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hv_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hρ]; rfl

private lemma trace_eq_sum_eigenbasis {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (A : Matrix ι ι ℂ) :
    ∑ j : ι, star (hB.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hB.eigenvectorBasis j).ofLp) = A.trace := by
  let U : Matrix ι ι ℂ := hB.eigenvectorUnitary
  have hUU : U * (star hB.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hsum : ∑ j : ι, star (hB.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hB.eigenvectorBasis j).ofLp) =
      ((star hB.eigenvectorUnitary : Matrix ι ι ℂ) * A * U).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply,
      U, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hsum, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

private lemma jensen_negMulLog_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {v : ι → ℂ} (hv : IsUnitVec v) :
    (star v ⬝ᵥ (cfc Real.negMulLog A *ᵥ v)).re ≤
      Real.negMulLog (star v ⬝ᵥ (A *ᵥ v)).re := by
  have hH := hA.isHermitian
  let w : ι → ℝ := fun k => Complex.normSq (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Complex.normSq_nonneg _
  have hw_sum : ∑ k : ι, w k = 1 := by
    have h1 : ∑ k : ι, (w k : ℂ) = star v ⬝ᵥ v := by
      have hU : ∑ k : ι, proj (hH.eigenvectorBasis k).ofLp = 1 := by
        ext i j
        have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
        simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] using this
      have h2 : star v ⬝ᵥ ((∑ k : ι, proj (hH.eigenvectorBasis k).ofLp) *ᵥ v) =
          ∑ k : ι, (w k : ℂ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
        have hconj : star v ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
            star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) *
            (starRingEnd ℂ) (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) = (w k : ℂ) :=
          Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
        rw [hconj, Complex.star_def, ← hns]
      rw [← h2, hU, Matrix.one_mulVec]
    have hre := congr_arg Complex.re h1
    rw [hv, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hquad : ∀ f : ℝ → ℝ,
      (star v ⬝ᵥ ((∑ k : ι, (f (hH.eigenvalues k) : ℂ) • proj (hH.eigenvectorBasis k).ofLp) *ᵥ v)).re =
      ∑ k : ι, w k * f (hH.eigenvalues k) := by
    intro f
    have h1 : star v ⬝ᵥ ((∑ k : ι, (f (hH.eigenvalues k) : ℂ) •
          proj (hH.eigenvectorBasis k).ofLp) *ᵥ v) =
        ∑ k : ι, ((w k * f (hH.eigenvalues k) : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mulVec, proj_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      have hconj : star v ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hconj]
      have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) *
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) = (w k : ℂ) := by
        simpa [w, Complex.star_def] using Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
      rw [Complex.ofReal_mul, ← hns]; ring
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hA_eq : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ k : ι, w k * hH.eigenvalues k := by
    conv_lhs => rw [spectral_sum hH]
    exact hquad id
  have hcfc_eq : (star v ⬝ᵥ (cfc Real.negMulLog A *ᵥ v)).re =
      ∑ k : ι, w k * Real.negMulLog (hH.eigenvalues k) := by
    rw [cfc_spectral_sum hH Real.negMulLog]
    exact hquad Real.negMulLog
  rw [hcfc_eq, hA_eq]
  simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := w) (p := hH.eigenvalues)
    (fun k _ => hw_nn k) hw_sum (fun k _ => hA.eigenvalues_nonneg k)

private lemma entropy_concave {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * entropy ρ₁ + (1 - p) * entropy ρ₂ ≤
      entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
  set σ : Matrix ι ι ℂ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
  have hσ_psd : σ.PosSemidef :=
    (real_smul_posSemidef h₁ hp0).add (real_smul_posSemidef h₂ (sub_nonneg.mpr hp1))
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  have hstep : ∀ j : ι,
      p * (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ (cfc Real.negMulLog ρ₁ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re +
      (1 - p) * (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ (cfc Real.negMulLog ρ₂ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re ≤
      Real.negMulLog (hσH.eigenvalues j) := by
    intro j
    set v : ι → ℂ := (hσH.eigenvectorBasis j).ofLp
    have hv : IsUnitVec v := by
      unfold IsUnitVec; simpa [v] using eigenvector_orthonormal hσH j j
    have hv_eig : σ *ᵥ v = (hσH.eigenvalues j : ℂ) • v := by
      simpa [v, Complex.real_smul] using hσH.mulVec_eigenvectorBasis j
    have hlam : hσH.eigenvalues j =
        p * (star v ⬝ᵥ (ρ₁ *ᵥ v)).re + (1 - p) * (star v ⬝ᵥ (ρ₂ *ᵥ v)).re := by
      have h1 : star v ⬝ᵥ (σ *ᵥ v) = (hσH.eigenvalues j : ℂ) := by
        rw [hv_eig, dotProduct_smul, hv, smul_eq_mul, mul_one]
      have h2 : star v ⬝ᵥ (σ *ᵥ v) =
          (p : ℂ) * (star v ⬝ᵥ (ρ₁ *ᵥ v)) + ((1 - p : ℝ) : ℂ) * (star v ⬝ᵥ (ρ₂ *ᵥ v)) := by
        simp [σ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      simpa using congr_arg Complex.re (h1.symm.trans h2)
    have hnn1 : 0 ≤ (star v ⬝ᵥ (ρ₁ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 v)).1
    have hnn2 : 0 ≤ (star v ⬝ᵥ (ρ₂ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 v)).1
    have hconc := Real.concaveOn_negMulLog.2 hnn1 hnn2 hp0 (sub_nonneg.mpr hp1) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hlam]
    calc p * (star v ⬝ᵥ (cfc Real.negMulLog ρ₁ *ᵥ v)).re +
          (1 - p) * (star v ⬝ᵥ (cfc Real.negMulLog ρ₂ *ᵥ v)).re
        ≤ p * Real.negMulLog (star v ⬝ᵥ (ρ₁ *ᵥ v)).re +
          (1 - p) * Real.negMulLog (star v ⬝ᵥ (ρ₂ *ᵥ v)).re :=
            add_le_add
              (mul_le_mul_of_nonneg_left (jensen_negMulLog_matrix h₁ hv) hp0)
              (mul_le_mul_of_nonneg_left (jensen_negMulLog_matrix h₂ hv) (sub_nonneg.mpr hp1))
      _ ≤ Real.negMulLog (p * (star v ⬝ᵥ (ρ₁ *ᵥ v)).re + (1 - p) * (star v ⬝ᵥ (ρ₂ *ᵥ v)).re) :=
            hconc
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htr1 : ∑ j : ι, (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ
      (cfc Real.negMulLog ρ₁ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re =
      (cfc Real.negMulLog ρ₁).trace.re := by
    rw [← Complex.re_sum, trace_eq_sum_eigenbasis hσH]
  have htr2 : ∑ j : ι, (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ
      (cfc Real.negMulLog ρ₂ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re =
      (cfc Real.negMulLog ρ₂).trace.re := by
    rw [← Complex.re_sum, trace_eq_sum_eigenbasis hσH]
  rw [htr1, htr2] at hsum
  rw [entropy_eq_sum_eigenvalues hσH]
  unfold entropy
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hsum (le_of_lt (Real.log_pos one_lt_two))

private lemma entropy_le_pinch {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix (Fin 2 × α) (Fin 2 × α) ℂ} (hM : M.PosSemidef) :
    entropy M ≤ entropy (fun p q => if p.1 = q.1 then M p q else 0) := by
  let U : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    Matrix.diagonal (fun p => if p.1 = 0 then (1 : ℂ) else -1)
  have hU_herm : Uᴴ = U := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [U, h0]
    · simp [U, Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
  have hU_unit : Uᴴ * U = 1 := by
    rw [hU_herm]
    ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [U, h0]
    · simp [U, Matrix.mul_apply, Matrix.diagonal_apply, hpq]
  have hUMU_psd : (U * M * Uᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hM.conjTranspose_mul_mul_same Uᴴ
  have hpinch : (fun p q : Fin 2 × α => if p.1 = q.1 then M p q else 0) =
      ((1 / 2 : ℝ) : ℂ) • M + ((1 - 1 / 2 : ℝ) : ℂ) • (U * M * Uᴴ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hmul : (U * M * Uᴴ) (i, a) (j, b) =
        (if i = 0 then (1 : ℂ) else -1) * M (i, a) (j, b) * (if j = 0 then (1 : ℂ) else -1) := by
      rw [hU_herm]; simp [U, Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hpinch]
  have hconc := entropy_concave hM hUMU_psd (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [entropy_conj_unitary hM.isHermitian hU_unit] at hconc
  linarith

private lemma negMulLog_mul_of_nonneg {a b : ℝ} :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [Real.negMulLog]; rw [Real.log_mul ha0 hb0]; ring

private lemma entropy_block_diag {α : Type} [Fintype α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    (p : ℝ) :
    entropy (fun x y : Fin 2 × α =>
      if x.1 = y.1 then
        if x.1 = 0 then (p : ℂ) * ρ₁ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ x.2 y.2
      else 0) =
    p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
  set hH₁ := h₁.1.isHermitian
  set hH₂ := h₂.1.isHermitian
  let c : Fin 2 × α → ℝ := fun k =>
    if k.1 = 0 then p * hH₁.eigenvalues k.2 else (1 - p) * hH₂.eigenvalues k.2
  let u : Fin 2 × α → (Fin 2 × α → ℂ) := fun k x =>
    if x.1 = k.1 then
      if k.1 = 0 then (hH₁.eigenvectorBasis k.2).ofLp x.2
      else (hH₂.eigenvectorBasis k.2).ofLp x.2
    else 0
  have hu_ortho : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, u]
    by_cases hkl1 : k.1 = l.1
    · rw [Finset.sum_eq_single k.1]
      · simp only [↓reduceIte, hkl1]
        by_cases h0 : l.1 = 0
        · simp only [h0, ↓reduceIte]
          have h := eigenvector_orthonormal hH₁ k.2 l.2
          have heq : (k = l) ↔ (k.2 = l.2) :=
            ⟨fun h' => congr_arg Prod.snd h', fun h' => Prod.ext hkl1 h'⟩
          simpa [heq, dotProduct] using h
        · simp only [h0, ↓reduceIte]
          have h := eigenvector_orthonormal hH₂ k.2 l.2
          have heq : (k = l) ↔ (k.2 = l.2) :=
            ⟨fun h' => congr_arg Prod.snd h', fun h' => Prod.ext hkl1 h'⟩
          simpa [heq, dotProduct] using h
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ k.1) h
    · have hkl : k ≠ l := fun h => hkl1 (congr_arg Prod.fst h)
      rw [if_neg hkl]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hi : i = k.1
      · simp [hi, hkl1]
      · simp [hi]
  have hB_eq : (fun x y : Fin 2 × α =>
      if x.1 = y.1 then
        if x.1 = 0 then (p : ℂ) * ρ₁ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ x.2 y.2
      else 0) = ∑ k ∈ Finset.univ, (c k : ℂ) • proj (u k) := by
    ext ⟨xi, xa⟩ ⟨yi, ya⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, c, u]
    have h0 : ∑ a : α, (p * hH₁.eigenvalues a : ℝ) *
        ((if xi = 0 then (hH₁.eigenvectorBasis a).ofLp xa else 0) *
         star (if yi = 0 then (hH₁.eigenvectorBasis a).ofLp ya else 0)) =
        if xi = 0 ∧ yi = 0 then (p : ℂ) * ρ₁ xa ya else 0 := by
      by_cases hx : xi = 0 <;> by_cases hy : yi = 0
      · simp only [hx, hy, and_self, ↓reduceIte]
        have hspec := congr_fun (congr_fun (spectral_sum hH₁) xa) ya
        rw [hspec]
        simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have h1 : ∑ a : α, ((1 - p) * hH₂.eigenvalues a : ℝ) *
        ((if xi = 1 then (hH₂.eigenvectorBasis a).ofLp xa else 0) *
         star (if yi = 1 then (hH₂.eigenvectorBasis a).ofLp ya else 0)) =
        if xi = 1 ∧ yi = 1 then ((1 - p : ℝ) : ℂ) * ρ₂ xa ya else 0 := by
      by_cases hx : xi = 1 <;> by_cases hy : yi = 1
      · simp only [hx, hy, and_self, ↓reduceIte]
        have hspec := congr_fun (congr_fun (spectral_sum hH₂) xa) ya
        rw [hspec]
        simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (∑ a : α, ↑(p * hH₁.eigenvalues a) *
          ((if xi = 0 then (hH₁.eigenvectorBasis a).ofLp xa else 0) *
           star (if yi = 0 then (hH₁.eigenvectorBasis a).ofLp ya else 0))) =
          if xi = 0 ∧ yi = 0 then (p : ℂ) * ρ₁ xa ya else 0 from by simpa using h0,
        show (∑ a : α, ↑((1 - p) * hH₂.eigenvalues a) *
          ((if xi = 1 then (hH₂.eigenvectorBasis a).ofLp xa else 0) *
           star (if yi = 1 then (hH₂.eigenvectorBasis a).ofLp ya else 0))) =
          if xi = 1 ∧ yi = 1 then ((1 - p : ℝ) : ℂ) * ρ₂ xa ya else 0 from by simpa using h1]
    fin_cases xi <;> fin_cases yi <;> simp
  unfold entropy
  rw [hB_eq, cfc_of_orthonormal_expansion Finset.univ c u hu_ortho Real.negMulLog Real.negMulLog_zero,
    Matrix.trace_sum]
  have htr : (∑ k : Fin 2 × α, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace) =
      ((∑ k : Fin 2 × α, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hu_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, Complex.ofReal_re]
  have hsum1 : ∑ a : α, hH₁.eigenvalues a = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH₁, h₁.2]; simp
  have hsum2 : ∑ a : α, hH₂.eigenvalues a = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH₂, h₂.2]; simp
  have hcsum : ∑ k : Fin 2 × α, Real.negMulLog (c k) =
      p * (∑ a : α, Real.negMulLog (hH₁.eigenvalues a)) +
      (1 - p) * (∑ a : α, Real.negMulLog (hH₂.eigenvalues a)) +
      Real.binEntropy p := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero]
    have ha : ∑ a : α, Real.negMulLog (p * hH₁.eigenvalues a) =
        p * (∑ a : α, Real.negMulLog (hH₁.eigenvalues a)) + Real.negMulLog p := by
      have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        negMulLog_mul_of_nonneg (a := p) (b := hH₁.eigenvalues a)
      rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
    have hb : ∑ a : α, Real.negMulLog ((1 - p) * hH₂.eigenvalues a) =
        (1 - p) * (∑ a : α, Real.negMulLog (hH₂.eigenvalues a)) + Real.negMulLog (1 - p) := by
      have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        negMulLog_mul_of_nonneg (a := 1 - p) (b := hH₂.eigenvalues a)
      rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum2, one_mul]
    rw [ha, hb]
    unfold Real.binEntropy
    simp only [Real.negMulLog, Real.log_inv]
    ring
  rw [hcsum, trace_cfc_eq_sum hH₁ Real.negMulLog, trace_cfc_eq_sum hH₂ Real.negMulLog,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re]
  unfold binEntropy2
  ring

private lemma entropy_transpose_herm {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy Mᵀ = entropy M := by
  let u : ι → ι → ℂ := fun k => star (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have h := congr_arg star (eigenvector_orthonormal hM k l)
    have hdot : star (u k) ⬝ᵥ u l =
        star (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [hdot, h]
    by_cases hkl : k = l <;> simp [hkl]
  have hMT : Mᵀ = ∑ k ∈ Finset.univ, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext i j
    have hij := congr_fun (congr_fun (spectral_sum hM) j) i
    simpa [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply,
      u, Pi.star_apply, star_star, mul_comm] using hij
  unfold entropy
  rw [hMT, cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu Real.negMulLog
    Real.negMulLog_zero, Matrix.trace_sum]
  have htr : ∑ k : ι, ((Real.negMulLog (hM.eigenvalues k) : ℂ) • proj (u k)).trace =
      ((∑ k : ι, Real.negMulLog (hM.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hu k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hM]; rfl

private lemma ptraceRight_proj_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : α × β → ℂ) :
    (ptraceRight (proj ψ)).PosSemidef := by
  let A : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceRight (proj ψ) = A * Aᴴ := by ext a₁ a₂; rfl
  rw [hR]
  simpa using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private lemma entropy_ptraceLeft_eq_ptraceRight_proj {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : α × β → ℂ) :
    entropy (ptraceLeft (proj ψ)) = entropy (ptraceRight (proj ψ)) := by
  let A : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceRight (proj ψ) = A * Aᴴ := by ext a₁ a₂; rfl
  have hL : (ptraceLeft (proj ψ))ᵀ = Aᴴ * A := by
    ext b₁ b₂
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, Matrix.transpose_apply, A]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hL_herm : (ptraceLeft (proj ψ)).IsHermitian := by
    ext b₁ b₂
    simp [ptraceLeft, proj, vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [← entropy_transpose_herm hL_herm, hL, hR]
  have hAA_psd : (A * Aᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  have hH := hAA_psd.isHermitian
  let s : Finset α := Finset.univ.filter (fun k => 0 < hH.eigenvalues k)
  let w : α → (β → ℂ) := fun k =>
    ((Real.sqrt (hH.eigenvalues k))⁻¹ : ℂ) • (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp)
  have hAu_zero : ∀ k : α, hH.eigenvalues k = 0 → Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
    intro k hk
    have hnorm : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
        (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) = 0 := by
      have h1 : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
          (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) =
          star (hH.eigenvectorBasis k).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (hH.eigenvectorBasis k).ofLp) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        trans ∑ b : β, ∑ a₁ : α, ∑ a₂ : α,
            star ((hH.eigenvectorBasis k).ofLp a₁) * A a₁ b *
              (star (A a₂ b) * (hH.eigenvectorBasis k).ofLp a₂)
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have heig : (A * Aᴴ) *ᵥ (hH.eigenvectorBasis k).ofLp =
          (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k).ofLp := by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis k
      rw [heig, hk]; simp
    ext b
    have hre := congr_arg Complex.re hnorm
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ x : β, 0 ≤ (star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x) *
        (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x).re := fun x => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.normSq_nonneg _
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm x)).mp hre b (Finset.mem_univ b)
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hb0
    exact Complex.normSq_eq_zero.mp hb0
  have hw_ortho : ∀ k ∈ s, ∀ l ∈ s, star (w k) ⬝ᵥ w l = if k = l then 1 else 0 := by
    intro k hk l hl
    have hk_pos : 0 < hH.eigenvalues k := (Finset.mem_filter.mp hk).2
    have hdot : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
        (Aᴴ *ᵥ (hH.eigenvectorBasis l).ofLp) =
        (hH.eigenvalues l : ℂ) * (if k = l then 1 else 0) := by
      have h1 : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
          (Aᴴ *ᵥ (hH.eigenvectorBasis l).ofLp) =
          star (hH.eigenvectorBasis k).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (hH.eigenvectorBasis l).ofLp) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        trans ∑ b : β, ∑ a₁ : α, ∑ a₂ : α,
            star ((hH.eigenvectorBasis k).ofLp a₁) * A a₁ b *
              (star (A a₂ b) * (hH.eigenvectorBasis l).ofLp a₂)
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have heig : (A * Aᴴ) *ᵥ (hH.eigenvectorBasis l).ofLp =
          (hH.eigenvalues l : ℂ) • (hH.eigenvectorBasis l).ofLp := by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis l
      rw [heig, dotProduct_smul, eigenvector_orthonormal hH k l, smul_eq_mul]
    simp only [w, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsq : (Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ) =
          (hH.eigenvalues k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hk_pos)]
      have hne : (Real.sqrt (hH.eigenvalues k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
      rw [← hsq]; field_simp [hne]
    · simp [hkl]
  have hAHA : Aᴴ * A = ∑ k ∈ s, (hH.eigenvalues k : ℂ) • proj (w k) := by
    have hU : ∑ k : α, proj (hH.eigenvectorBasis k).ofLp = 1 := by
      ext i j
      have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
      simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] using this
    calc Aᴴ * A = Aᴴ * (∑ k : α, proj (hH.eigenvectorBasis k).ofLp) * A := by
          rw [hU, Matrix.mul_one]
      _ = ∑ k : α, Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ k ∈ s, Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hks => ?_
          have hle : hH.eigenvalues k ≤ 0 :=
            not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
          have h0 : hH.eigenvalues k = 0 := le_antisymm hle (hAA_psd.eigenvalues_nonneg k)
          have hv0 := hAu_zero k h0
          ext b₁ b₂
          have h1 : (Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A) b₁ b₂ =
              (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₁ *
                star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₂) := by
            simp only [Matrix.mul_apply, proj, vecMulVec_apply, mulVec, dotProduct,
              Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
          rw [h1, hv0]; simp
      _ = ∑ k ∈ s, (hH.eigenvalues k : ℂ) • proj (w k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_pos : 0 < hH.eigenvalues k := (Finset.mem_filter.mp hk).2
          ext b₁ b₂
          have h1 : (Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A) b₁ b₂ =
              (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₁ *
                star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₂) := by
            simp only [Matrix.mul_apply, proj, vecMulVec_apply, mulVec, dotProduct,
              Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
          rw [h1]
          simp only [Matrix.smul_apply, proj, vecMulVec_apply, w, Pi.smul_apply, Pi.star_apply,
            smul_eq_mul, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hsq : (Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ) =
              (hH.eigenvalues k : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hk_pos)]
          have hne : (Real.sqrt (hH.eigenvalues k) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
          rw [← hsq]; field_simp [hne]
  unfold entropy
  rw [hAHA, cfc_of_orthonormal_expansion s hH.eigenvalues w hw_ortho Real.negMulLog
    Real.negMulLog_zero, Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (hH.eigenvalues k) : ℂ) • proj (w k)).trace =
      ((∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hw_ortho k hk k hk]; simp
  rw [htr, Complex.ofReal_re]
  have hsum_eq : ∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) =
      ∑ k : α, Real.negMulLog (hH.eigenvalues k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hks => ?_
    have hle : hH.eigenvalues k ≤ 0 :=
      not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    have h0 : hH.eigenvalues k = 0 := le_antisymm hle (hAA_psd.eigenvalues_nonneg k)
    simp [h0]
  rw [hsum_eq, ← entropy_eq_sum_eigenvalues hH]; rfl

private lemma cfc_sqrt_mul_self {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    (cfc Real.sqrt ρ).IsHermitian ∧ cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  have hH := hρ.isHermitian
  constructor
  · rw [cfc_spectral_sum hH Real.sqrt]
    change (∑ k : α, (Real.sqrt (hH.eigenvalues k) : ℂ) • proj (hH.eigenvectorBasis k).ofLp)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian _).eq]
  · rw [cfc_spectral_sum hH Real.sqrt]
    conv_rhs => rw [spectral_sum hH]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
        eigenvector_orthonormal hH k k]
      simp only [↓reduceIte, one_smul]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]; rfl
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hH k l]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma ptraceLeft_purificationProj {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ptraceLeft (proj (purification ρ)) = ρ := by
  obtain ⟨hS_herm, hSS⟩ := cfc_sqrt_mul_self hρ
  ext q₁ q₂
  simp only [ptraceLeft, proj, vecMulVec_apply, purification, Pi.star_apply]
  have h1 : ∑ r : α, cfc Real.sqrt ρ q₁ r * star (cfc Real.sqrt ρ q₂ r) =
      (cfc Real.sqrt ρ * cfc Real.sqrt ρ) q₁ q₂ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congr_fun (congr_fun hS_herm.eq r) q₂
    simp only [Matrix.conjTranspose_apply] at this; rw [this]
  rw [h1, hSS]

private lemma ptraceRight_purificationProj {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ptraceRight (proj (purification ρ)) = ρᵀ := by
  obtain ⟨hS_herm, hSS⟩ := cfc_sqrt_mul_self hρ
  ext r₁ r₂
  simp only [ptraceRight, proj, vecMulVec_apply, purification, Pi.star_apply,
    Matrix.transpose_apply]
  have h1 : ∑ q : α, cfc Real.sqrt ρ q r₁ * star (cfc Real.sqrt ρ q r₂) =
      (cfc Real.sqrt ρ * cfc Real.sqrt ρ) r₂ r₁ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := congr_fun (congr_fun hS_herm.eq r₂) q
    simp only [Matrix.conjTranspose_apply] at this; rw [this, mul_comm]
  rw [h1, hSS]

private lemma entropy_convex_upper {α : Type} [Fintype α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤
      p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
  let ψ₁ : α × α → ℂ := purification ρ₁
  let ψ₂ : α × α → ℂ := purification ρ₂
  let Ψ : (Fin 2 × α) × α → ℂ := fun x =>
    if x.1.1 = 0 then (Real.sqrt p : ℂ) * ψ₁ (x.1.2, x.2)
    else (Real.sqrt (1 - p) : ℂ) * ψ₂ (x.1.2, x.2)
  have hsq1 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsq2 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  have hleft : ptraceLeft (proj Ψ) = (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂ := by
    ext q₁ q₂
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Ψ, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have ht1 : ∑ r : α, ((Real.sqrt p : ℂ) * ψ₁ (r, q₁)) * star ((Real.sqrt p : ℂ) * ψ₁ (r, q₂)) =
        (p : ℂ) * ρ₁ q₁ q₂ := by
      have hpur := congr_fun (congr_fun (ptraceLeft_purificationProj h₁.1) q₁) q₂
      simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply] at hpur
      rw [← hpur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq1]; ring
    have ht2 : ∑ r : α, ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₁)) *
          star ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₂)) =
        ((1 - p : ℝ) : ℂ) * ρ₂ q₁ q₂ := by
      have hpur := congr_fun (congr_fun (ptraceLeft_purificationProj h₂.1) q₁) q₂
      simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply] at hpur
      rw [← hpur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq2]; ring
    rw [ht1, ht2]
  have hpinch_eq : (fun x y : Fin 2 × α => if x.1 = y.1 then ptraceRight (proj Ψ) x y else 0) =
      (fun x y : Fin 2 × α =>
        if x.1 = y.1 then
          if x.1 = 0 then (p : ℂ) * ρ₁ᵀ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ᵀ x.2 y.2
        else 0) := by
    ext x y
    by_cases hxy : x.1 = y.1
    · simp only [hxy, ↓reduceIte]
      by_cases hy0 : y.1 = 0
      · have hx0 : x.1 = 0 := hxy.trans hy0
        simp only [hy0, ↓reduceIte, ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Ψ, hx0]
        have hpur := congr_fun (congr_fun (ptraceRight_purificationProj h₁.1) x.2) y.2
        simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply] at hpur
        rw [← hpur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq1]; ring
      · have hx0 : x.1 ≠ 0 := by rwa [hxy]
        simp only [hy0, ↓reduceIte, ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Ψ, hx0]
        have hpur := congr_fun (congr_fun (ptraceRight_purificationProj h₂.1) x.2) y.2
        simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply] at hpur
        rw [← hpur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq2]; ring
    · simp [hxy]
  have hR_psd : (ptraceRight (proj Ψ)).PosSemidef := ptraceRight_proj_posSemidef Ψ
  have h₁T : IsDensity ρ₁ᵀ := by
    refine ⟨?_, by simp [Matrix.trace_transpose, h₁.2]⟩
    rw [← ptraceRight_purificationProj h₁.1]
    exact ptraceRight_proj_posSemidef ψ₁
  have h₂T : IsDensity ρ₂ᵀ := by
    refine ⟨?_, by simp [Matrix.trace_transpose, h₂.2]⟩
    rw [← ptraceRight_purificationProj h₂.1]
    exact ptraceRight_proj_posSemidef ψ₂
  let M_pinch : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    fun x y => if x.1 = y.1 then ptraceRight (proj Ψ) x y else 0
  let M_block : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    fun x y => if x.1 = y.1 then
      if x.1 = 0 then (p : ℂ) * ρ₁ᵀ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ᵀ x.2 y.2
    else 0
  have hpinch_eq' : M_pinch = M_block := hpinch_eq
  calc entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂)
      = entropy (ptraceLeft (proj Ψ)) := by rw [hleft]
    _ = entropy (ptraceRight (proj Ψ)) := entropy_ptraceLeft_eq_ptraceRight_proj Ψ
    _ ≤ entropy M_pinch := entropy_le_pinch hR_psd
    _ = entropy M_block := by rw [hpinch_eq']
    _ = p * entropy ρ₁ᵀ + (1 - p) * entropy ρ₂ᵀ + binEntropy2 p :=
          entropy_block_diag h₁T h₂T p
    _ = p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
          rw [entropy_transpose_herm h₁.1.isHermitian, entropy_transpose_herm h₂.1.isHermitian]

private lemma binEntropy2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy2 p ≤ 1 := by
  have hconc := Real.concaveOn_negMulLog.2 hp0 (sub_nonneg.mpr hp1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hhalf : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [hhalf] at hconc
  have hnml : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    simp only [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hnml] at hconc
  have hbin : Real.binEntropy p ≤ Real.log 2 := by
    unfold Real.binEntropy
    simp only [Real.negMulLog, Real.log_inv] at hconc ⊢
    linarith
  unfold binEntropy2
  exact (div_le_one (Real.log_pos one_lt_two)).mpr hbin

private lemma traceAbs_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    traceAbs M = ∑ k : ι, |hM.eigenvalues k| := by
  have hM2 : Mᴴ * M = ∑ k ∈ Finset.univ, ((hM.eigenvalues k ^ 2 : ℝ) : ℂ) •
      proj (hM.eigenvectorBasis k).ofLp := by
    rw [hM.eq]
    conv_lhs => rw [spectral_sum hM]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
        eigenvector_orthonormal hM k k]
      simp only [↓reduceIte, one_smul]
      rw [← Complex.ofReal_mul, sq]; rfl
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hM k l]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  unfold traceAbs
  rw [hM2, cfc_of_orthonormal_expansion Finset.univ (fun k => hM.eigenvalues k ^ 2)
    (fun k => (hM.eigenvectorBasis k).ofLp)
    (fun k _ l _ => eigenvector_orthonormal hM k l) Real.sqrt Real.sqrt_zero, Matrix.trace_sum]
  have htr : ∑ k : ι, ((Real.sqrt (hM.eigenvalues k ^ 2) : ℂ) •
        proj (hM.eigenvectorBasis k).ofLp).trace =
      ((∑ k : ι, |hM.eigenvalues k| : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hM k k, Real.sqrt_sq_eq_abs]; simp
  rw [htr, Complex.ofReal_re]

private lemma afw_continuity_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂) :
    |entropy ρ₁ - entropy ρ₂| ≤
      (traceAbs (ρ₁ - ρ₂) / 2) * Real.logb 2 (Fintype.card ι) + 2 := by
  set T : ℝ := traceAbs (ρ₁ - ρ₂) / 2
  set Δ : Matrix ι ι ℂ := ρ₁ - ρ₂
  have hΔH : Δ.IsHermitian := h₁.1.isHermitian.sub h₂.1.isHermitian
  have hT_eq : T = (∑ k : ι, |hΔH.eigenvalues k|) / 2 := by
    change traceAbs Δ / 2 = _
    rw [traceAbs_eq_sum_abs_eigenvalues hΔH]
  have hT_nn : 0 ≤ T := by
    rw [hT_eq]
    exact div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (by norm_num)
  have hT_le1 : T ≤ 1 := by
    have hstep : ∀ k : ι, |hΔH.eigenvalues k| ≤
        (star (hΔH.eigenvectorBasis k).ofLp ⬝ᵥ (ρ₁ *ᵥ (hΔH.eigenvectorBasis k).ofLp)).re +
        (star (hΔH.eigenvectorBasis k).ofLp ⬝ᵥ (ρ₂ *ᵥ (hΔH.eigenvectorBasis k).ofLp)).re := by
      intro k
      set v : ι → ℂ := (hΔH.eigenvectorBasis k).ofLp
      have hv : star v ⬝ᵥ v = 1 := by simpa [v] using eigenvector_orthonormal hΔH k k
      have heig : Δ *ᵥ v = (hΔH.eigenvalues k : ℂ) • v := by
        simpa [v, Complex.real_smul] using hΔH.mulVec_eigenvectorBasis k
      have hdiff : hΔH.eigenvalues k = (star v ⬝ᵥ (ρ₁ *ᵥ v)).re - (star v ⬝ᵥ (ρ₂ *ᵥ v)).re := by
        have h1 : star v ⬝ᵥ (Δ *ᵥ v) = (hΔH.eigenvalues k : ℂ) := by
          rw [heig, dotProduct_smul, hv, smul_eq_mul, mul_one]
        have h2 : star v ⬝ᵥ (Δ *ᵥ v) = star v ⬝ᵥ (ρ₁ *ᵥ v) - star v ⬝ᵥ (ρ₂ *ᵥ v) := by
          rw [Matrix.sub_mulVec, dotProduct_sub]
        simpa using congr_arg Complex.re (h1.symm.trans h2)
      have ha : 0 ≤ (star v ⬝ᵥ (ρ₁ *ᵥ v)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁.1).2 v)).1
      have hb : 0 ≤ (star v ⬝ᵥ (ρ₂ *ᵥ v)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂.1).2 v)).1
      rw [hdiff]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : ∑ k : ι, |hΔH.eigenvalues k| ≤ ρ₁.trace.re + ρ₂.trace.re := by
      calc ∑ k : ι, |hΔH.eigenvalues k|
          ≤ ∑ k : ι, ((star (hΔH.eigenvectorBasis k).ofLp ⬝ᵥ (ρ₁ *ᵥ (hΔH.eigenvectorBasis k).ofLp)).re +
              (star (hΔH.eigenvectorBasis k).ofLp ⬝ᵥ (ρ₂ *ᵥ (hΔH.eigenvectorBasis k).ofLp)).re) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = ρ₁.trace.re + ρ₂.trace.re := by
            rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
              trace_eq_sum_eigenbasis hΔH ρ₁, trace_eq_sum_eigenbasis hΔH ρ₂]
    rw [h₁.2, h₂.2, Complex.one_re] at hsum
    rw [hT_eq]; linarith
  by_cases hT0 : T = 0
  · have hall0 : ∀ k : ι, hΔH.eigenvalues k = 0 := by
      rw [hT_eq] at hT0
      have hsum0 : ∑ k : ι, |hΔH.eigenvalues k| = 0 := by linarith
      intro k
      exact abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp hsum0 k (Finset.mem_univ k))
    have hΔ0 : Δ = 0 := by
      rw [spectral_sum hΔH]; exact Finset.sum_eq_zero fun k _ => by simp [hall0 k]
    have hEq : ρ₁ = ρ₂ := sub_eq_zero.mp hΔ0
    rw [hEq, sub_self, abs_zero]
    change 0 ≤ T * Real.logb 2 (Fintype.card ι) + 2
    rw [hT0]; norm_num
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    set Δpos : Matrix ι ι ℂ := ∑ k : ι, ((max (hΔH.eigenvalues k) 0 : ℝ) : ℂ) •
      proj (hΔH.eigenvectorBasis k).ofLp
    set Δneg : Matrix ι ι ℂ := ∑ k : ι, ((max (-hΔH.eigenvalues k) 0 : ℝ) : ℂ) •
      proj (hΔH.eigenvectorBasis k).ofLp
    have hΔ_split : Δ = Δpos - Δneg := by
      rw [spectral_sum hΔH]
      simp only [Δpos, Δneg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul, ← Complex.ofReal_sub]
      congr 2; exact (max_zero_sub_max_neg_zero_eq_self (hΔH.eigenvalues k)).symm
    have hΔpos_psd : Δpos.PosSemidef :=
      posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
    have hΔneg_psd : Δneg.PosSemidef :=
      posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
    have htr_pos : Δpos.trace = ((∑ k : ι, max (hΔH.eigenvalues k) 0 : ℝ) : ℂ) := by
      rw [Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hΔH k k]; simp
    have htr_neg : Δneg.trace = ((∑ k : ι, max (-hΔH.eigenvalues k) 0 : ℝ) : ℂ) := by
      rw [Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hΔH k k]; simp
    have hsum_diff : ∑ k : ι, max (hΔH.eigenvalues k) 0 - ∑ k : ι, max (-hΔH.eigenvalues k) 0 = 0 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ k : ι, max (hΔH.eigenvalues k) 0 - max (-hΔH.eigenvalues k) 0 = hΔH.eigenvalues k :=
        fun k => max_zero_sub_max_neg_zero_eq_self _
      simp_rw [h1]
      rw [sum_eigenvalues_eq_trace_re hΔH]
      simp [Δ, Matrix.trace_sub, h₁.2, h₂.2]
    have hsum_add : ∑ k : ι, max (hΔH.eigenvalues k) 0 + ∑ k : ι, max (-hΔH.eigenvalues k) 0 = 2 * T := by
      rw [← Finset.sum_add_distrib, hT_eq]
      have h1 : ∀ k : ι, max (hΔH.eigenvalues k) 0 + max (-hΔH.eigenvalues k) 0 = |hΔH.eigenvalues k| := by
        intro k
        rcases le_total (hΔH.eigenvalues k) 0 with hk | hk
        · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk, zero_add]
        · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk, add_zero]
      simp_rw [h1]; ring
    have hpos_T : ∑ k : ι, max (hΔH.eigenvalues k) 0 = T := by linarith
    have hneg_T : ∑ k : ι, max (-hΔH.eigenvalues k) 0 = T := by linarith
    set σpos : Matrix ι ι ℂ := ((T⁻¹ : ℝ) : ℂ) • Δpos
    set σneg : Matrix ι ι ℂ := ((T⁻¹ : ℝ) : ℂ) • Δneg
    have hσpos : IsDensity σpos := by
      refine ⟨real_smul_posSemidef hΔpos_psd (inv_nonneg.mpr hT_nn), ?_⟩
      rw [Matrix.trace_smul, htr_pos, hpos_T, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hT_pos), Complex.ofReal_one]
    have hσneg : IsDensity σneg := by
      refine ⟨real_smul_posSemidef hΔneg_psd (inv_nonneg.mpr hT_nn), ?_⟩
      rw [Matrix.trace_smul, htr_neg, hneg_T, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hT_pos), Complex.ofReal_one]
    set q : ℝ := T / (1 + T)
    have h1T_pos : 0 < 1 + T := by linarith
    have hq0 : 0 ≤ q := div_nonneg hT_nn (le_of_lt h1T_pos)
    have hq1 : q ≤ 1 := (div_le_one h1T_pos).mpr (by linarith)
    have h1mq : 1 - q = 1 / (1 + T) := by
      simp only [q]; field_simp [ne_of_gt h1T_pos]; ring
    have hmix : ((1 - q : ℝ) : ℂ) • ρ₁ + (q : ℂ) • σneg =
        ((1 - q : ℝ) : ℂ) • ρ₂ + (q : ℂ) • σpos := by
      have hqT : (q : ℂ) * ((T⁻¹ : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [h1mq]; simp only [q]; field_simp [ne_of_gt hT_pos, ne_of_gt h1T_pos]
      have hdiff : ρ₁ - ρ₂ = Δpos - Δneg := hΔ_split
      have h1 : ρ₁ + Δneg = ρ₂ + Δpos := by
        calc ρ₁ + Δneg = (ρ₁ - ρ₂) + ρ₂ + Δneg := by abel
          _ = (Δpos - Δneg) + ρ₂ + Δneg := by rw [hdiff]
          _ = ρ₂ + Δpos := by abel
      calc ((1 - q : ℝ) : ℂ) • ρ₁ + (q : ℂ) • σneg
          = ((1 - q : ℝ) : ℂ) • ρ₁ + ((q : ℂ) * ((T⁻¹ : ℝ) : ℂ)) • Δneg := by rw [smul_smul]
        _ = ((1 - q : ℝ) : ℂ) • (ρ₁ + Δneg) := by rw [hqT, smul_add]
        _ = ((1 - q : ℝ) : ℂ) • (ρ₂ + Δpos) := by rw [h1]
        _ = ((1 - q : ℝ) : ℂ) • ρ₂ + ((q : ℂ) * ((T⁻¹ : ℝ) : ℂ)) • Δpos := by rw [smul_add, hqT]
        _ = ((1 - q : ℝ) : ℂ) • ρ₂ + (q : ℂ) • σpos := by rw [smul_smul]
    have hH2_le : (1 + T) * binEntropy2 q ≤ 2 := by
      have := binEntropy2_le_one hq0 hq1
      nlinarith
    have h1mq' : (1 + T) * (1 - q) = 1 := by rw [h1mq]; field_simp [ne_of_gt h1T_pos]
    have hq' : (1 + T) * q = T := by simp only [q]; field_simp [ne_of_gt h1T_pos]
    have hbound1 : entropy ρ₁ - entropy ρ₂ ≤ T * Real.logb 2 (Fintype.card ι) + 2 := by
      have hlow := entropy_concave hσneg.1 h₁.1 hq0 hq1
      have hhigh := entropy_convex_upper hσpos h₂ hq0 hq1
      rw [add_comm ((q : ℂ) • σneg), hmix, add_comm (((1 - q : ℝ) : ℂ) • ρ₂)] at hlow
      have hcomb : (1 - q) * entropy ρ₁ + q * entropy σneg ≤
          (1 - q) * entropy ρ₂ + q * entropy σpos + binEntropy2 q := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1T_pos)
      have hL : (1 + T) * ((1 - q) * entropy ρ₁ + q * entropy σneg) =
          entropy ρ₁ + T * entropy σneg := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₁ + ((1 + T) * q) * entropy σneg := by ring
          _ = entropy ρ₁ + T * entropy σneg := by rw [h1mq', hq', one_mul]
      have hR : (1 + T) * ((1 - q) * entropy ρ₂ + q * entropy σpos + binEntropy2 q) =
          entropy ρ₂ + T * entropy σpos + (1 + T) * binEntropy2 q := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₂ + ((1 + T) * q) * entropy σpos +
              (1 + T) * binEntropy2 q := by ring
          _ = entropy ρ₂ + T * entropy σpos + (1 + T) * binEntropy2 q := by rw [h1mq', hq', one_mul]
      rw [hL, hR] at hmul
      have hσpos_le := entropy_le_logb_card hσpos
      have hσneg_nn := entropy_nonneg hσneg
      nlinarith
    have hbound2 : entropy ρ₂ - entropy ρ₁ ≤ T * Real.logb 2 (Fintype.card ι) + 2 := by
      have hlow := entropy_concave hσpos.1 h₂.1 hq0 hq1
      have hhigh := entropy_convex_upper hσneg h₁ hq0 hq1
      rw [add_comm ((q : ℂ) • σpos), ← hmix, add_comm (((1 - q : ℝ) : ℂ) • ρ₁)] at hlow
      have hcomb : (1 - q) * entropy ρ₂ + q * entropy σpos ≤
          (1 - q) * entropy ρ₁ + q * entropy σneg + binEntropy2 q := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1T_pos)
      have hL : (1 + T) * ((1 - q) * entropy ρ₂ + q * entropy σpos) =
          entropy ρ₂ + T * entropy σpos := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₂ + ((1 + T) * q) * entropy σpos := by ring
          _ = entropy ρ₂ + T * entropy σpos := by rw [h1mq', hq', one_mul]
      have hR : (1 + T) * ((1 - q) * entropy ρ₁ + q * entropy σneg + binEntropy2 q) =
          entropy ρ₁ + T * entropy σneg + (1 + T) * binEntropy2 q := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₁ + ((1 + T) * q) * entropy σneg +
              (1 + T) * binEntropy2 q := by ring
          _ = entropy ρ₁ + T * entropy σneg + (1 + T) * binEntropy2 q := by rw [h1mq', hq', one_mul]
      rw [hL, hR] at hmul
      have hσneg_le := entropy_le_logb_card hσneg
      have hσpos_nn := entropy_nonneg hσpos
      nlinarith
    exact abs_le.mpr ⟨by linarith, hbound1⟩

private lemma ptraceRight_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Matrix (α × β) (α × β) ℂ} (hR : R.PosSemidef) :
    (ptraceRight R).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ptraceRight, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := congr_fun (congr_fun hR.1.eq (i, b)) (j, b)
    simpa [Matrix.conjTranspose_apply] using this
  · have hsum : star x ⬝ᵥ (ptraceRight R *ᵥ x) =
        ∑ b : β, star (fun p : α × β => if p.2 = b then x p.1 else 0) ⬝ᵥ
          (R *ᵥ (fun p : α × β => if p.2 = b then x p.1 else 0)) := by
      simp only [dotProduct, mulVec, ptraceRight, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply, Fintype.sum_prod_type]
      trans ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (x a₁) * R (a₁, b) (a₂, b) * x a₂
      · calc ∑ a₁ : α, ∑ a₂ : α, ∑ b : β, star (x a₁) * (R (a₁, b) (a₂, b) * x a₂)
            = ∑ a₁ : α, ∑ b : β, ∑ a₂ : α, star (x a₁) * (R (a₁, b) (a₂, b) * x a₂) :=
                Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          _ = ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (x a₁) * (R (a₁, b) (a₂, b) * x a₂) :=
                Finset.sum_comm
          _ = ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (x a₁) * R (a₁, b) (a₂, b) * x a₂ :=
                Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a₁ _ =>
                  Finset.sum_congr rfl fun a₂ _ => by ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b]
          · simp [mul_assoc]
          · intro b₂ _ hb₂; simp [hb₂]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro b₁ _ hb₁; simp [hb₁]
        · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsum]
    refine Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _

private lemma trace_ptraceRight {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (R : Matrix (α × β) (α × β) ℂ) :
    (ptraceRight R).trace = R.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceRight, Fintype.sum_prod_type]

private lemma ptraceLeft_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Matrix (α × β) (α × β) ℂ} (hR : R.PosSemidef) :
    (ptraceLeft R).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ptraceLeft, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congr_fun (congr_fun hR.1.eq (a, i)) (a, j)
    simpa [Matrix.conjTranspose_apply] using this
  · have hsum : star x ⬝ᵥ (ptraceLeft R *ᵥ x) =
        ∑ a : α, star (fun p : α × β => if p.1 = a then x p.2 else 0) ⬝ᵥ
          (R *ᵥ (fun p : α × β => if p.1 = a then x p.2 else 0)) := by
      simp only [dotProduct, mulVec, ptraceLeft, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply, Fintype.sum_prod_type]
      trans ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * R (a, b₁) (a, b₂) * x b₂
      · calc ∑ b₁ : β, ∑ b₂ : β, ∑ a : α, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂)
            = ∑ b₁ : β, ∑ a : α, ∑ b₂ : β, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂) :=
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
          _ = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂) :=
                Finset.sum_comm
          _ = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * R (a, b₁) (a, b₂) * x b₂ :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b₁ _ =>
                  Finset.sum_congr rfl fun b₂ _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          · intro a₂ _ ha₂; simp [ha₂]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro a₁ _ ha₁; simp [ha₁]
        · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum]
    refine Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _

private lemma trace_ptraceLeft {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (R : Matrix (α × β) (α × β) ℂ) :
    (ptraceLeft R).trace = R.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceLeft, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma traceAbs_sub_le_trace_add {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceAbs (A - B) ≤ A.trace.re + B.trace.re := by
  have hH : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  rw [traceAbs_eq_sum_abs_eigenvalues hH]
  have hstep : ∀ k : ι, |hH.eigenvalues k| ≤
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis k).ofLp)).re +
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (B *ᵥ (hH.eigenvectorBasis k).ofLp)).re := by
    intro k
    set v : ι → ℂ := (hH.eigenvectorBasis k).ofLp
    have hv : star v ⬝ᵥ v = 1 := by simpa [v] using eigenvector_orthonormal hH k k
    have heig : (A - B) *ᵥ v = (hH.eigenvalues k : ℂ) • v := by
      simpa [v, Complex.real_smul] using hH.mulVec_eigenvectorBasis k
    have hdiff : hH.eigenvalues k = (star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re := by
      have h1 : star v ⬝ᵥ ((A - B) *ᵥ v) = (hH.eigenvalues k : ℂ) := by
        rw [heig, dotProduct_smul, hv, smul_eq_mul, mul_one]
      have h2 : star v ⬝ᵥ ((A - B) *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) - star v ⬝ᵥ (B *ᵥ v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      simpa using congr_arg Complex.re (h1.symm.trans h2)
    have ha : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v)).1
    have hb : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v)).1
    rw [hdiff]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc ∑ k : ι, |hH.eigenvalues k|
      ≤ ∑ k : ι, ((star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis k).ofLp)).re +
          (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (B *ᵥ (hH.eigenvectorBasis k).ofLp)).re) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = A.trace.re + B.trace.re := by
        rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
          trace_eq_sum_eigenbasis hH A, trace_eq_sum_eigenbasis hH B]

private lemma traceAbs_ptraceRight_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {X : Matrix (α × β) (α × β) ℂ} (hX : X.IsHermitian) :
    traceAbs (ptraceRight X) ≤ traceAbs X := by
  set Xpos : Matrix (α × β) (α × β) ℂ := ∑ k : α × β, ((max (hX.eigenvalues k) 0 : ℝ) : ℂ) •
    proj (hX.eigenvectorBasis k).ofLp
  set Xneg : Matrix (α × β) (α × β) ℂ := ∑ k : α × β, ((max (-hX.eigenvalues k) 0 : ℝ) : ℂ) •
    proj (hX.eigenvectorBasis k).ofLp
  have hX_split : X = Xpos - Xneg := by
    rw [spectral_sum hX]
    simp only [Xpos, Xneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]
    congr 2; exact (max_zero_sub_max_neg_zero_eq_self (hX.eigenvalues k)).symm
  have hXp : Xpos.PosSemidef :=
    posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hXn : Xneg.PosSemidef :=
    posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hRsub : ptraceRight X = ptraceRight Xpos - ptraceRight Xneg := by
    ext i j; simp [hX_split, ptraceRight, Finset.sum_sub_distrib]
  rw [hRsub]
  calc traceAbs (ptraceRight Xpos - ptraceRight Xneg)
      ≤ (ptraceRight Xpos).trace.re + (ptraceRight Xneg).trace.re :=
        traceAbs_sub_le_trace_add (ptraceRight_posSemidef hXp) (ptraceRight_posSemidef hXn)
    _ = Xpos.trace.re + Xneg.trace.re := by rw [trace_ptraceRight, trace_ptraceRight]
    _ = traceAbs X := by
        rw [traceAbs_eq_sum_abs_eigenvalues hX]
        have htrp : Xpos.trace.re = ∑ k : α × β, max (hX.eigenvalues k) 0 := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hX k k]; simp
        have htrn : Xneg.trace.re = ∑ k : α × β, max (-hX.eigenvalues k) 0 := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hX k k]; simp
        rw [htrp, htrn, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases le_total (hX.eigenvalues k) 0 with hk | hk
        · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk, zero_add]
        · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk, add_zero]

private lemma traceAbs_add_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceAbs (A + B) ≤ traceAbs A + traceAbs B := by
  set Ap : Matrix ι ι ℂ := ∑ k : ι, ((max (hA.eigenvalues k) 0 : ℝ) : ℂ) • proj (hA.eigenvectorBasis k).ofLp
  set An : Matrix ι ι ℂ := ∑ k : ι, ((max (-hA.eigenvalues k) 0 : ℝ) : ℂ) • proj (hA.eigenvectorBasis k).ofLp
  set Bp : Matrix ι ι ℂ := ∑ k : ι, ((max (hB.eigenvalues k) 0 : ℝ) : ℂ) • proj (hB.eigenvectorBasis k).ofLp
  set Bn : Matrix ι ι ℂ := ∑ k : ι, ((max (-hB.eigenvalues k) 0 : ℝ) : ℂ) • proj (hB.eigenvectorBasis k).ofLp
  have hAs : A = Ap - An := by
    rw [spectral_sum hA]; simp only [Ap, An, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]; congr 2; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hBs : B = Bp - Bn := by
    rw [spectral_sum hB]; simp only [Bp, Bn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]; congr 2; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hAp : Ap.PosSemidef := posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hAn : An.PosSemidef := posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hBp : Bp.PosSemidef := posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hBn : Bn.PosSemidef := posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hAB : A + B = (Ap + Bp) - (An + Bn) := by rw [hAs, hBs]; abel
  rw [hAB]
  calc traceAbs ((Ap + Bp) - (An + Bn))
      ≤ (Ap + Bp).trace.re + (An + Bn).trace.re :=
        traceAbs_sub_le_trace_add (hAp.add hBp) (hAn.add hBn)
    _ = (Ap.trace.re + An.trace.re) + (Bp.trace.re + Bn.trace.re) := by
        simp only [Matrix.trace_add, Complex.add_re]; ring
    _ = traceAbs A + traceAbs B := by
        have htr : ∀ (X : Matrix ι ι ℂ) (hX : X.IsHermitian),
            (∑ k : ι, ((max (hX.eigenvalues k) 0 : ℝ) : ℂ) • proj (hX.eigenvectorBasis k).ofLp).trace.re +
            (∑ k : ι, ((max (-hX.eigenvalues k) 0 : ℝ) : ℂ) • proj (hX.eigenvectorBasis k).ofLp).trace.re =
            traceAbs X := by
          intro X hX
          rw [traceAbs_eq_sum_abs_eigenvalues hX, Matrix.trace_sum, Matrix.trace_sum,
            Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, Matrix.trace_smul, trace_proj, eigenvector_orthonormal hX k k]
          simp only [↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_re]
          rcases le_total (hX.eigenvalues k) 0 with hk | hk
          · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk, zero_add]
          · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk, add_zero]
        rw [htr A hA, htr B hB]







private lemma traceAbs_proj_sub_density_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℂ} (hφ : IsUnitVec φ) {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    traceAbs (proj φ - ρ) ≤ 2 * Real.sqrt (2 * (1 - expect φ ρ)) := by
  set Δ : Matrix ι ι ℂ := proj φ - ρ
  have hΔH : Δ.IsHermitian := (proj_isHermitian φ).sub hρ.1.isHermitian
  let e : ι → ι → ℂ := fun k => (hΔH.eigenvectorBasis k).ofLp
  let lam : ι → ℝ := hΔH.eigenvalues
  have hlam_sum : ∑ k : ι, lam k = 0 := by
    rw [sum_eigenvalues_eq_trace_re hΔH]
    have hφ1 : star φ ⬝ᵥ φ = 1 := hφ
    simp [Δ, Matrix.trace_sub, trace_proj, hφ1, hρ.2]
  set posIdx : Finset ι := Finset.univ.filter (fun k => 0 < lam k)
  have hta_eq : traceAbs Δ = 2 * ∑ k ∈ posIdx, lam k := by
    rw [traceAbs_eq_sum_abs_eigenvalues hΔH]
    have hsplit : ∑ k : ι, (|lam k| + lam k) = 2 * ∑ k ∈ posIdx, lam k := by
      rw [Finset.mul_sum]
      calc ∑ k : ι, (|lam k| + lam k)
          = ∑ k ∈ posIdx, (|lam k| + lam k) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            have hle : lam k ≤ 0 := not_lt.mp fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
            rw [abs_of_nonpos hle]; ring
        _ = ∑ k ∈ posIdx, 2 * lam k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [abs_of_pos (Finset.mem_filter.mp hk).2]; ring
    rw [Finset.sum_add_distrib, hlam_sum, add_zero] at hsplit
    exact hsplit
  have heig : ∀ k : ι, Δ *ᵥ e k = (lam k : ℂ) • e k := fun k => by
    conv_lhs => rw [spectral_sum hΔH]
    rw [Matrix.sum_mulVec, Finset.sum_eq_single k]
    · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hΔH k k]; simp [e, lam]
    · intro l _ hlk
      rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hΔH l k]; simp [hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hcard : ∀ k₁ ∈ posIdx, ∀ k₂ ∈ posIdx, k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    have hl₁ : 0 < lam k₁ := (Finset.mem_filter.mp hk₁).2
    have hl₂ : 0 < lam k₂ := (Finset.mem_filter.mp hk₂).2
    set c₁ : ℂ := star φ ⬝ᵥ e k₁
    set c₂ : ℂ := star φ ⬝ᵥ e k₂
    have hquad_nonpos : ∀ u : ι → ℂ, star φ ⬝ᵥ u = 0 → (star u ⬝ᵥ (Δ *ᵥ u)).re ≤ 0 := by
      intro u hu
      have hpu : proj φ *ᵥ u = 0 := by rw [proj_mulVec, hu, zero_smul]
      have h1 : star u ⬝ᵥ (Δ *ᵥ u) = -(star u ⬝ᵥ (ρ *ᵥ u)) := by
        simp only [Δ, Matrix.sub_mulVec, hpu, zero_sub, dotProduct_neg]
      rw [h1, Complex.neg_re]
      linarith [(Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 u)).1]
    by_cases hc₁ : c₁ = 0
    · have hle := hquad_nonpos (e k₁) hc₁
      rw [heig k₁, dotProduct_smul, eigenvector_orthonormal hΔH k₁ k₁] at hle
      simp at hle; linarith
    · let u : ι → ℂ := c₂ • e k₁ - c₁ • e k₂
      have huφ : star φ ⬝ᵥ u = 0 := by
        simp only [u, dotProduct_sub, dotProduct_smul, smul_eq_mul]; change c₂ * c₁ - c₁ * c₂ = 0; ring
      have hle := hquad_nonpos u huφ
      have hΔu : Δ *ᵥ u = (c₂ * (lam k₁ : ℂ)) • e k₁ - (c₁ * (lam k₂ : ℂ)) • e k₂ := by
        simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, heig, smul_smul]
      have hcalc : star u ⬝ᵥ (Δ *ᵥ u) =
          ((lam k₁ * Complex.normSq c₂ + lam k₂ * Complex.normSq c₁ : ℝ) : ℂ) := by
        rw [hΔu]
        simp only [u, e, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, eigenvector_orthonormal hΔH k₁ k₁,
          eigenvector_orthonormal hΔH k₂ k₂, eigenvector_orthonormal hΔH k₁ k₂,
          eigenvector_orthonormal hΔH k₂ k₁, ↓reduceIte, if_neg hne, if_neg (Ne.symm hne),
          mul_one, mul_zero, sub_zero, zero_sub, neg_neg]
        have h1 : star c₂ * (c₂ * (lam k₁ : ℂ)) = ((lam k₁ * Complex.normSq c₂ : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← Complex.mul_conj c₂, ← Complex.star_def]; ring
        have h2 : star c₁ * (c₁ * (lam k₂ : ℂ)) = ((lam k₂ * Complex.normSq c₁ : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← Complex.mul_conj c₁, ← Complex.star_def]; ring
        rw [Complex.ofReal_add, ← h1, ← h2]; ring
      rw [hcalc, Complex.ofReal_re] at hle
      have hpos1 : 0 ≤ lam k₁ * Complex.normSq c₂ := mul_nonneg (le_of_lt hl₁) (Complex.normSq_nonneg _)
      have hpos2 : 0 < lam k₂ * Complex.normSq c₁ := mul_pos hl₂ (Complex.normSq_pos.mpr hc₁)
      linarith
  have htr_sq : ∑ k : ι, lam k ^ 2 ≤ 2 * (1 - expect φ ρ) := by
    have hsum_sq : (Δ * Δ).trace.re = ∑ k : ι, lam k ^ 2 := by
      have hΔ2 : Δ * Δ = ∑ k : ι, ((lam k ^ 2 : ℝ) : ℂ) • proj (e k) := by
        conv_lhs => rw [spectral_sum hΔH]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
            eigenvector_orthonormal hΔH k k]
          simp only [↓reduceIte, one_smul]; congr 1; push_cast; ring
        · intro l _ hlk
          rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hΔH k l]
          simp [Ne.symm hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hΔ2, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hΔH k k]
      simp [← Complex.ofReal_pow]
    have hΔ2_exp : (Δ * Δ).trace = (proj φ * proj φ).trace - (proj φ * ρ).trace -
        (ρ * proj φ).trace + (ρ * ρ).trace := by
      simp only [Δ, sub_mul, mul_sub, Matrix.trace_sub]; ring
    have ht1 : (proj φ * proj φ).trace = 1 := by
      rw [proj_mul_proj, hφ, one_smul]
      change (proj φ).trace = 1
      rw [trace_proj, hφ]
    have ht2 : (proj φ * ρ).trace = star φ ⬝ᵥ (ρ *ᵥ φ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, vecMulVec_apply,
        dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have ht3 : (ρ * proj φ).trace = star φ ⬝ᵥ (ρ *ᵥ φ) := by
      rw [Matrix.trace_mul_comm, ht2]
    have ht4 : (ρ * ρ).trace.re ≤ 1 := by
      have hHρ := hρ.1.isHermitian
      have hsumρ : ∑ j : ι, hHρ.eigenvalues j = 1 := by
        rw [sum_eigenvalues_eq_trace_re hHρ, hρ.2]; simp
      have hρ2 : (ρ * ρ).trace.re = ∑ j : ι, hHρ.eigenvalues j ^ 2 := by
        have hsq : ρ * ρ = ∑ j : ι, ((hHρ.eigenvalues j ^ 2 : ℝ) : ℂ) • proj (hHρ.eigenvectorBasis j).ofLp := by
          conv_lhs => rw [spectral_sum hHρ]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
              eigenvector_orthonormal hHρ j j]
            simp only [↓reduceIte, one_smul]; congr 1; push_cast; ring
          · intro l _ hlj
            rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hHρ j l]
            simp [Ne.symm hlj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsq, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hHρ j j]
        simp [← Complex.ofReal_pow]
      rw [hρ2, ← hsumρ]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn := hρ.1.eigenvalues_nonneg j
      have hle1 : hHρ.eigenvalues j ≤ 1 := by
        rw [← hsumρ]
        exact Finset.single_le_sum (fun l _ => hρ.1.eigenvalues_nonneg l) (Finset.mem_univ j)
      nlinarith
    rw [← hsum_sq, hΔ2_exp, ht1, ht2, ht3]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    change 1 - expect φ ρ - expect φ ρ + (ρ * ρ).trace.re ≤ 2 * (1 - expect φ ρ)
    linarith
  rw [hta_eq]
  rcases posIdx.eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
  · rw [hemp, Finset.sum_empty, mul_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · have hpos_eq : posIdx = {k₀} := by
      ext k; simp only [Finset.mem_singleton]
      exact ⟨fun hk => hcard k hk k₀ hk₀, fun h => h ▸ hk₀⟩
    rw [hpos_eq, Finset.sum_singleton]
    have hl0 : 0 ≤ lam k₀ := le_of_lt (Finset.mem_filter.mp hk₀).2
    have hsq_le : lam k₀ ^ 2 ≤ 2 * (1 - expect φ ρ) :=
      le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (lam k)) (Finset.mem_univ k₀)) htr_sq
    have hle : lam k₀ ≤ Real.sqrt (2 * (1 - expect φ ρ)) := by
      rw [← Real.sqrt_sq hl0]; exact Real.sqrt_le_sqrt hsq_le
    linarith

/-! ### Channel operations and entanglement fidelity -/

private lemma isChannel_comp {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {F : Op b c} {G : Op a b} (hF : IsChannel F) (hG : IsChannel G) :
    IsChannel (F ∘ G) := by
  obtain ⟨k₁, A, hA_eq, hA_tp⟩ := hF
  obtain ⟨k₂, B, hB_eq, hB_tp⟩ := hG
  refine ⟨k₁ * k₂, fun idx => A (finProdFinEquiv.symm idx).1 * B (finProdFinEquiv.symm idx).2, ?_, ?_⟩
  · intro X
    simp only [Function.comp_apply, hA_eq, hB_eq]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin k₂, ∑ i : Fin k₁, (B j)ᴴ * (A i)ᴴ * (A i * B j)
        = ∑ j : Fin k₂, (B j)ᴴ * (∑ i : Fin k₁, (A i)ᴴ * A i) * B j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]
      _ = ∑ j : Fin k₂, (B j)ᴴ * B j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hA_tp, Matrix.mul_one]
      _ = 1 := hB_tp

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

private lemma isChannel_tensorPow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (N : ℕ) {χ : Op a b} (hχ : IsChannel χ) :
    IsChannel (tensorPow N χ) := by
  obtain ⟨k, K, hK_eq, hK_tp⟩ := hχ
  let e := (Fintype.equivFin (Fin N → Fin k)).symm
  let A : (Fin N → Fin k) → Matrix (Fin N → b) (Fin N → a) ℂ :=
    fun f u v => ∏ m : Fin N, K (f m) (u m) (v m)
  refine ⟨Fintype.card (Fin N → Fin k), fun idx => A (e idx), ?_, ?_⟩
  · intro X
    dsimp only
    rw [Equiv.sum_comp e (fun f => A f * X * (A f)ᴴ)]
    ext u v
    rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have hK_single : ∀ (x y : Fin N → a) (m : Fin N),
        χ (Matrix.single (x m) (y m) 1) (u m) (v m) =
        ∑ j : Fin k, K j (u m) (x m) * star (K j (v m) (y m)) := by
      intro x y m
      rw [hK_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (y m)]
      · rw [Finset.sum_eq_single (x m)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have h0 : ∑ r : a, K j (u m) r * (if x m = r ∧ y m = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hK_single]
    have hprod : ∀ x y : Fin N → a,
        ∏ m : Fin N, ∑ j : Fin k, K j (u m) (x m) * star (K j (v m) (y m)) =
        ∑ f : Fin N → Fin k, (∏ m : Fin N, K (f m) (u m) (x m)) *
          star (∏ m : Fin N, K (f m) (v m) (y m)) := by
      intro x y
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x : Fin N → a, ∑ y : Fin N → a, ∑ f : Fin N → Fin k,
          X x y * ((∏ m, K (f m) (u m) (x m)) * star (∏ m, K (f m) (v m) (y m)))
        = ∑ x : Fin N → a, ∑ f : Fin N → Fin k, ∑ y : Fin N → a,
          X x y * ((∏ m, K (f m) (u m) (x m)) * star (∏ m, K (f m) (v m) (y m))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f : Fin N → Fin k, ∑ x : Fin N → a, ∑ y : Fin N → a,
          X x y * ((∏ m, K (f m) (u m) (x m)) * star (∏ m, K (f m) (v m) (y m))) :=
            Finset.sum_comm
      _ = ∑ f : Fin N → Fin k, ∑ y : Fin N → a,
          (∑ x : Fin N → a, (∏ m, K (f m) (u m) (x m)) * X x y) *
            star (∏ m, K (f m) (v m) (y m)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
  · dsimp only
    rw [Equiv.sum_comp e (fun f => (A f)ᴴ * A f)]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have hfactor : ∑ f : Fin N → Fin k, ∑ u : Fin N → b,
        star (∏ m : Fin N, K (f m) (u m) (x m)) * (∏ m : Fin N, K (f m) (u m) (y m)) =
        ∏ m : Fin N, ∑ j : Fin k, ∑ u_m : b, star (K j u_m (x m)) * K j u_m (y m) := by
      have h1 : ∀ f : Fin N → Fin k, ∑ u : Fin N → b,
          star (∏ m : Fin N, K (f m) (u m) (x m)) * (∏ m : Fin N, K (f m) (u m) (y m)) =
          ∏ m : Fin N, ∑ u_m : b, star (K (f m) u_m (x m)) * K (f m) u_m (y m) := by
        intro f
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [star_prod, ← Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun m j => ∑ u_m : b, star (K j u_m (x m)) * K j u_m (y m))]
    rw [hfactor]
    have htp_entry : ∀ m : Fin N,
        ∑ j : Fin k, ∑ u_m : b, star (K j u_m (x m)) * K j u_m (y m) =
        (1 : Matrix a a ℂ) (x m) (y m) := by
      intro m
      have := congr_fun (congr_fun hK_tp (x m)) (y m)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [htp_entry, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ m : Fin N, x m ≠ y m := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨m, hm⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace := by
        refine Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma idTensor_posSemidef {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) {Y : Matrix (r × a) (r × a) ℂ} (hY : Y.PosSemidef) :
    (idTensor r F Y).PosSemidef := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  have hid : idTensor r F Y =
      ∑ i : Fin k, kroneckerMap (· * ·) (1 : Matrix r r ℂ) (A i) * Y *
        (kroneckerMap (· * ·) (1 : Matrix r r ℂ) (A i))ᴴ := by
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    let Yblk : Matrix a a ℂ := fun u v => Y (r₁, u) (r₂, v)
    change F Yblk b₁ b₂ = _
    rw [hA_eq Yblk]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Yblk]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ x : r, ∑ y : a,
        (∑ z : r, ∑ w : a, (if r₁ = z then (1 : ℂ) else 0) * A i b₁ w * Y (z, w) (x, y)) *
          star ((if r₂ = x then (1 : ℂ) else 0) * A i b₂ y) =
        ∑ y : a, (∑ w : a, A i b₁ w * Y (r₁, w) (r₂, y)) * star (A i b₂ y) := by
      rw [Finset.sum_eq_single r₂]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.sum_eq_single r₁]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    exact h1.symm
  rw [hid]
  refine posSemidef_sum Finset.univ _ fun i _ => ?_
  simpa [Matrix.conjTranspose_conjTranspose] using
    hY.conjTranspose_mul_mul_same (kroneckerMap (· * ·) (1 : Matrix r r ℂ) (A i))ᴴ

private lemma ptraceRight_idTensor_channel {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) (Y : Matrix (r × a) (r × a) ℂ) :
    ptraceRight (idTensor r F Y) = ptraceRight Y := by
  ext r₁ r₂
  let Yblk : Matrix a a ℂ := fun u v => Y (r₁, u) (r₂, v)
  have h1 : (ptraceRight (idTensor r F Y)) r₁ r₂ = (F Yblk).trace := rfl
  rw [h1, isChannel_trace hF Yblk]
  rfl

private lemma idTensor_comp {r a b c : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (F : Op b c) (G : Op a b) (Y : Matrix (r × a) (r × a) ℂ) :
    idTensor r (F ∘ G) Y = idTensor r F (idTensor r G Y) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rfl

private lemma entFidelity_eq_expect_purification {r c : Type} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] {ρ : Matrix c c ℂ} (hρ : IsDensity ρ)
    {ψ : r × c → ℂ} (hpur : ptraceLeft (proj ψ) = ρ)
    {F : Op c c} (hF : IsChannel F) :
    entFidelity ρ F = expect ψ (idTensor r F (proj ψ)) := by
  obtain ⟨k, K, hK_eq, hK_tp⟩ := hF
  have htr : (F ρ).trace = 1 := by rw [isChannel_trace ⟨k, K, hK_eq, hK_tp⟩, hρ.2]
  have hnum : (∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c,
      ρ j l * star (ρ j' l') * F (Matrix.single j j' 1) l l') =
      ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
    have hF_single : ∀ j j' l l' : c,
        F (Matrix.single j j' 1) l l' = ∑ i : Fin k, K i l j * star (K i l' j') := by
      intro j j' l l'
      rw [hK_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single j]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro v _ hv
        have h0 : ∑ u : c, K i l u * (if j = u ∧ j' = v then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j') h
    simp_rw [hF_single, Finset.mul_sum]
    calc ∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c, ∑ i : Fin k,
          ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
        = ∑ i : Fin k, ∑ l : c, ∑ j : c, ∑ l' : c, ∑ j' : c,
          (K i l j * ρ j l) * (star (K i l' j') * star (ρ j' l')) := by
            trans ∑ j : c, ∑ l : c, ∑ j' : c, ∑ i : Fin k, ∑ l' : c,
                ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j' _ => Finset.sum_comm
            trans ∑ j : c, ∑ l : c, ∑ i : Fin k, ∑ j' : c, ∑ l' : c,
                ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
            trans ∑ j : c, ∑ i : Fin k, ∑ l : c, ∑ j' : c, ∑ l' : c,
                ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ i : Fin k, (K i * ρ).trace * star ((K i * ρ).trace) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l' _ => ?_
            rw [Finset.mul_sum]
  have hexp : star ψ ⬝ᵥ (idTensor r F (proj ψ) *ᵥ ψ) =
      ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
    have hblk : ∀ (r₁ r₂ : r) (q₁ q₂ : c),
        idTensor r F (proj ψ) (r₁, q₁) (r₂, q₂) =
        ∑ i : Fin k, (∑ u : c, K i q₁ u * ψ (r₁, u)) * star (∑ v : c, K i q₂ v * ψ (r₂, v)) := by
      intro r₁ r₂ q₁ q₂
      let Pblk : Matrix c c ℂ := fun u v => proj ψ (r₁, u) (r₂, v)
      change F Pblk q₁ q₂ = _
      rw [hK_eq Pblk]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [Pblk, proj, vecMulVec_apply, Pi.star_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, hblk]
    have hinner : ∀ (r₁ : r) (q₁ : c) (r₂ : r) (q₂ : c),
        star (ψ (r₁, q₁)) *
          ((∑ i : Fin k, (∑ u : c, K i q₁ u * ψ (r₁, u)) * star (∑ v : c, K i q₂ v * ψ (r₂, v))) *
            ψ (r₂, q₂)) =
        ∑ i : Fin k,
          (∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)) *
            star (∑ v : c, star (ψ (r₂, q₂)) * K i q₂ v * ψ (r₂, v)) := by
      intro r₁ q₁ r₂ q₂
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    simp_rw [Finset.mul_sum, hinner]
    trans ∑ i : Fin k,
        (∑ r₁ : r, ∑ q₁ : c, ∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)) *
          star (∑ r₂ : r, ∑ q₂ : c, ∑ v : c, star (ψ (r₂, q₂)) * K i q₂ v * ψ (r₂, v))
    · trans ∑ r₁ : r, ∑ q₁ : c, ∑ r₂ : r, ∑ i : Fin k, ∑ q₂ : c,
          (∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)) *
            star (∑ v : c, star (ψ (r₂, q₂)) * K i q₂ v * ψ (r₂, v))
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun r₂ _ => Finset.sum_comm
      trans ∑ r₁ : r, ∑ q₁ : c, ∑ i : Fin k, ∑ r₂ : r, ∑ q₂ : c,
          (∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)) *
            star (∑ v : c, star (ψ (r₂, q₂)) * K i q₂ v * ψ (r₂, v))
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
      trans ∑ r₁ : r, ∑ i : Fin k, ∑ q₁ : c, ∑ r₂ : r, ∑ q₂ : c,
          (∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)) *
            star (∑ v : c, star (ψ (r₂, q₂)) * K i q₂ v * ψ (r₂, v))
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [star_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have htrK : ∑ r₁ : r, ∑ q₁ : c, ∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u) =
          (K i * ρ).trace := by
        rw [← hpur]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceLeft, proj,
          vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        calc ∑ r₁ : r, ∑ q₁ : c, ∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u)
            = ∑ q₁ : c, ∑ r₁ : r, ∑ u : c, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u) :=
              Finset.sum_comm
          _ = ∑ q₁ : c, ∑ u : c, ∑ r₁ : r, star (ψ (r₁, q₁)) * K i q₁ u * ψ (r₁, u) :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
          _ = ∑ q₁ : c, ∑ u : c, ∑ r₁ : r, K i q₁ u * (ψ (r₁, u) * star (ψ (r₁, q₁))) :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun r₁ _ => by ring
      rw [htrK]
  unfold entFidelity expect
  rw [htr, Complex.one_re, div_one, hnum, hexp]

private lemma build_post_channel {s c : Type} [Fintype s] [DecidableEq s]
    [Fintype c] [DecidableEq c]
    (ψ : s × c → ℂ) (hψ_unit : IsUnitVec ψ)
    (ρ_out : Matrix (s × s) (s × s) ℂ) (hρ_out_dens : IsDensity ρ_out)
    (hR_out_eq : ptraceRight ρ_out = ptraceRight (proj ψ))
    (Ψ : s × (s × Option s) → ℂ) (hΨ_pur : ptraceRight (proj Ψ) = ptraceRight ρ_out)
    (hΨ_exp : expect Ψ (Matrix.reindex (Equiv.prodAssoc s s (Option s)) (Equiv.prodAssoc s s (Option s))
        (tensorState ρ_out (Matrix.single (none : Option s) (none : Option s) 1))) =
        lambdaMax hρ_out_dens.1.isHermitian ^ 2) :
    ∃ T : Op s c, IsChannel T ∧
      lambdaMax hρ_out_dens.1.isHermitian ^ 2 ≤ expect ψ (idTensor s T ρ_out) := by
  set σ : Matrix s s ℂ := ptraceRight (proj ψ)
  have hσ_psd : σ.PosSemidef := ptraceRight_proj_posSemidef ψ
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  have hσ_eq_Ψ : ptraceRight (proj Ψ) = σ := hΨ_pur.trans hR_out_eq
  let M_Ψ : Matrix s (s × Option s) ℂ := fun r bc => Ψ (r, bc)
  let M_ψ : Matrix s c ℂ := fun r x => ψ (r, x)
  have hMΨ : M_Ψ * M_Ψᴴ = σ := by rw [← hσ_eq_Ψ]; ext r₁ r₂; rfl
  have hMψ : M_ψ * M_ψᴴ = σ := by ext r₁ r₂; rfl
  let posS : Finset s := Finset.univ.filter (fun j => 0 < hσH.eigenvalues j)
  let vS : s → (s × Option s) → ℂ := fun j =>
    (((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) • (M_Ψᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp)
  let wS : s → c → ℂ := fun j =>
    (((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) • (M_ψᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp)
  have hM_ortho : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (M : Matrix s γ ℂ),
      M * Mᴴ = σ →
      (∀ j : s, hσH.eigenvalues j = 0 → Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp = 0) ∧
      (∀ j ∈ posS, ∀ l ∈ posS,
        star ((((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp)) ⬝ᵥ
        ((((Real.sqrt (hσH.eigenvalues l))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ (hσH.eigenvectorBasis l).ofLp)) =
          if j = l then 1 else 0) := by
    intro γ _ _ M hM
    have hdot_gen : ∀ j l : s,
        star (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) ⬝ᵥ (Mᴴ *ᵥ (hσH.eigenvectorBasis l).ofLp) =
        (hσH.eigenvalues l : ℂ) * (if j = l then 1 else 0) := by
      intro j l
      have h1 : star (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) ⬝ᵥ (Mᴴ *ᵥ (hσH.eigenvectorBasis l).ofLp) =
          star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ (hσH.eigenvectorBasis l).ofLp) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        trans ∑ g : γ, ∑ r₁ : s, ∑ r₂ : s,
            star ((hσH.eigenvectorBasis j).ofLp r₁) * M r₁ g *
              (star (M r₂ g) * (hσH.eigenvectorBasis l).ofLp r₂)
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun g _ => by ring
      rw [h1, hM]
      have heig : σ *ᵥ (hσH.eigenvectorBasis l).ofLp =
          (hσH.eigenvalues l : ℂ) • (hσH.eigenvectorBasis l).ofLp := by
        simpa [Complex.real_smul] using hσH.mulVec_eigenvectorBasis l
      rw [heig, dotProduct_smul, eigenvector_orthonormal hσH j l, smul_eq_mul]
    constructor
    · intro j hj
      have hnorm : star (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) ⬝ᵥ
          (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) = 0 := by rw [hdot_gen j j, hj]; simp
      ext g
      have hre := congr_arg Complex.re hnorm
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ x : γ, 0 ≤ (star ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) x) *
          (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) x).re := fun x => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.normSq_nonneg _
      have hg0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm x)).mp hre g (Finset.mem_univ g)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hg0
      exact Complex.normSq_eq_zero.mp hg0
    · intro j hj l hl
      have hj_pos : 0 < hσH.eigenvalues j := (Finset.mem_filter.mp hj).2
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot_gen j l,
        Complex.star_def, Complex.conj_ofReal]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte, mul_one]
        have hsq : (Real.sqrt (hσH.eigenvalues j) : ℂ) * (Real.sqrt (hσH.eigenvalues j) : ℂ) =
            (hσH.eigenvalues j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hj_pos)]
        have hne : (Real.sqrt (hσH.eigenvalues j) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hj_pos))
        rw [← hsq]; push_cast; field_simp [hne]
      · simp [hjl]
  obtain ⟨hMΨ_zero, hvS_ortho⟩ := hM_ortho M_Ψ hMΨ
  obtain ⟨hMψ_zero, hwS_ortho⟩ := hM_ortho M_ψ hMψ
  have hSchmidt : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (M : Matrix s γ ℂ),
      (∀ j : s, hσH.eigenvalues j = 0 → Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp = 0) →
      ∀ (r : s) (g : γ), M r g = ∑ j ∈ posS,
        (Real.sqrt (hσH.eigenvalues j) : ℂ) * (hσH.eigenvectorBasis j).ofLp r *
          star ((((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) *
            (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g) := by
    intro γ _ _ M hM0 r g
    have hU : ∑ j : s, proj (hσH.eigenvectorBasis j).ofLp = 1 := by
      ext r₁ r₂
      have := congr_fun (congr_fun (Unitary.coe_mul_star_self hσH.eigenvectorUnitary) r₁) r₂
      simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] using this
    have h1 : M r g = ((∑ j : s, proj (hσH.eigenvectorBasis j).ofLp) * M) r g := by
      rw [hU, Matrix.one_mul]
    rw [h1, Matrix.sum_mul, Matrix.sum_apply]
    have hterm : ∀ j : s, (proj (hσH.eigenvectorBasis j).ofLp * M) r g =
        (hσH.eigenvectorBasis j).ofLp r * star ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g) := by
      intro j
      simp only [Matrix.mul_apply, proj, vecMulVec_apply, mulVec, dotProduct,
        Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => by ring
    simp_rw [hterm]
    symm
    calc ∑ j ∈ posS, (Real.sqrt (hσH.eigenvalues j) : ℂ) * (hσH.eigenvectorBasis j).ofLp r *
            star ((((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) *
              (Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g)
        = ∑ j ∈ posS, (hσH.eigenvectorBasis j).ofLp r *
            star ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_pos : 0 < hσH.eigenvalues j := (Finset.mem_filter.mp hj).2
          have hne : (Real.sqrt (hσH.eigenvalues j) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hj_pos))
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          have hcancel : (Real.sqrt (hσH.eigenvalues j) : ℂ) *
              (((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) = 1 := by
            push_cast; exact mul_inv_cancel₀ hne
          calc (Real.sqrt (hσH.eigenvalues j) : ℂ) * (hσH.eigenvectorBasis j).ofLp r *
                ((((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ) *
                  (starRingEnd ℂ) ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g))
              = ((Real.sqrt (hσH.eigenvalues j) : ℂ) *
                  (((Real.sqrt (hσH.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
                ((hσH.eigenvectorBasis j).ofLp r *
                  (starRingEnd ℂ) ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g)) := by ring
            _ = _ := by rw [hcancel, one_mul]
      _ = ∑ j : s, (hσH.eigenvectorBasis j).ofLp r *
            star ((Mᴴ *ᵥ (hσH.eigenvectorBasis j).ofLp) g) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          have hle : hσH.eigenvalues j ≤ 0 :=
            not_lt.mp (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          have h0 : hσH.eigenvalues j = 0 := le_antisymm hle (hσ_psd.eigenvalues_nonneg j)
          rw [hM0 j h0]; simp
  let V : Matrix c (s × Option s) ℂ :=
    fun x bc => ∑ j ∈ posS, star (wS j x) * vS j bc
  have hV_star_V : Vᴴ * V = ∑ j ∈ posS, proj (star (vS j)) := by
    ext bc₁ bc₂
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply]
    simp only [V, star_sum, star_mul', star_star]
    have hV_exp : ∀ x : c,
        (∑ j ∈ posS, wS j x * star (vS j bc₁)) * (∑ l ∈ posS, star (wS l x) * vS l bc₂) =
        ∑ j ∈ posS, ∑ l ∈ posS, wS j x * star (vS j bc₁) * (star (wS l x) * vS l bc₂) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp_rw [hV_exp]
    calc ∑ x : c, ∑ j ∈ posS, ∑ l ∈ posS,
          wS j x * star (vS j bc₁) * (star (wS l x) * vS l bc₂)
        = ∑ j ∈ posS, ∑ l ∈ posS,
          (∑ x : c, wS j x * star (wS l x)) * (star (vS j bc₁) * vS l bc₂) := by
            trans ∑ j ∈ posS, ∑ x : c, ∑ l ∈ posS,
                wS j x * star (vS j bc₁) * (star (wS l x) * vS l bc₂)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ j ∈ posS, star (vS j bc₁) * vS j bc₂ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_eq_single j]
            · have h1 : ∑ x : c, wS j x * star (wS j x) = 1 := by
                have ho := hwS_ortho j hj j hj
                simp only [↓reduceIte, dotProduct, Pi.star_apply] at ho
                rw [← ho]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
              rw [h1, one_mul]
            · intro l hl hlj
              have h0 : ∑ x : c, wS j x * star (wS l x) = 0 := by
                have ho := hwS_ortho l hl j hj
                simp only [if_neg hlj, dotProduct, Pi.star_apply] at ho
                rw [← ho]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
              rw [h0, zero_mul]
            · intro h; exact absurd hj h
  have h1mVV_psd : (1 - Vᴴ * V).PosSemidef := by
    have hP_herm : (Vᴴ * V).IsHermitian := by
      change (Vᴴ * V)ᴴ = Vᴴ * V; simp [Matrix.conjTranspose_mul]
    have hP_idem : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
      rw [hV_star_V, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · rw [proj_mul_proj]
        have h1 : star (star (vS j)) ⬝ᵥ star (vS j) = 1 := by
          have ho := congr_arg star (hvS_ortho j hj j hj)
          simp only [↓reduceIte, star_one, dotProduct, Pi.star_apply, star_sum, star_mul',
            star_star] at ho ⊢
          exact ho
        rw [h1, one_smul]; rfl
      · intro l hl hlj
        rw [proj_mul_proj]
        have h0 : star (star (vS j)) ⬝ᵥ star (vS l) = 0 := by
          have ho := congr_arg star (hvS_ortho j hj l hl)
          simp only [if_neg (Ne.symm hlj), star_zero, dotProduct, Pi.star_apply, star_sum,
            star_mul', star_star] at ho ⊢
          exact ho
        rw [h0, zero_smul]
      · intro h; exact absurd hj h
    have hQ : 1 - Vᴴ * V = (1 - Vᴴ * V)ᴴ * (1 - Vᴴ * V) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
      abel
    rw [hQ]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hVdag_ψ : ∀ (r : s) (bc : s × Option s),
      ∑ x : c, star (V x bc) * ψ (r, x) = Ψ (r, bc) := by
    intro r bc
    have hψ_sch : ∀ x : c, ψ (r, x) = ∑ l ∈ posS,
        (Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x) :=
      fun x => hSchmidt M_ψ hMψ_zero r x
    have hΨ_sch : Ψ (r, bc) = ∑ l ∈ posS,
        (Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (vS l bc) :=
      hSchmidt M_Ψ hMΨ_zero r bc
    rw [hΨ_sch]
    simp_rw [hψ_sch]
    simp only [V, star_sum, star_mul', star_star]
    have hterm : ∀ x : c,
        (∑ j ∈ posS, wS j x * star (vS j bc)) *
          (∑ l ∈ posS, (Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x)) =
        ∑ j ∈ posS, ∑ l ∈ posS,
          wS j x * star (vS j bc) *
            ((Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x)) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp_rw [hterm]
    calc ∑ x : c, ∑ j ∈ posS, ∑ l ∈ posS,
          wS j x * star (vS j bc) *
            ((Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x))
        = ∑ l ∈ posS, ∑ j ∈ posS,
            (∑ x : c, wS j x * star (wS l x)) *
              ((Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (vS j bc)) := by
            trans ∑ j ∈ posS, ∑ x : c, ∑ l ∈ posS,
                wS j x * star (vS j bc) *
                  ((Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x))
            · exact Finset.sum_comm
            trans ∑ j ∈ posS, ∑ l ∈ posS, ∑ x : c,
                wS j x * star (vS j bc) *
                  ((Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r * star (wS l x))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ l ∈ posS, (Real.sqrt (hσH.eigenvalues l) : ℂ) * (hσH.eigenvectorBasis l).ofLp r *
            star (vS l bc) := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [Finset.sum_eq_single l]
            · have h1 : ∑ x : c, wS l x * star (wS l x) = 1 := by
                have ho := hwS_ortho l hl l hl
                simp only [↓reduceIte, dotProduct, Pi.star_apply] at ho
                rw [← ho]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
              rw [h1, one_mul]
            · intro j hj hjl
              have h0 : ∑ x : c, wS j x * star (wS l x) = 0 := by
                have ho := hwS_ortho l hl j hj
                simp only [if_neg (Ne.symm hjl), dotProduct, Pi.star_apply] at ho
                rw [← ho]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
              rw [h0, zero_mul]
            · intro h; exact absurd hl h
  let A₀ : Matrix c s ℂ := fun x y => V x (y, none)
  have hQ_psd : (1 - A₀ᴴ * A₀).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · change (1 - A₀ᴴ * A₀)ᴴ = 1 - A₀ᴴ * A₀
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    · let z' : s × Option s → ℂ := fun bc => if bc.2 = none then z bc.1 else 0
      have hq : star z ⬝ᵥ ((1 - A₀ᴴ * A₀) *ᵥ z) = star z' ⬝ᵥ ((1 - Vᴴ * V) *ᵥ z') := by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have h1 : star z' ⬝ᵥ z' = star z ⬝ᵥ z := by
          simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_option, z']
          simp
        have h2 : star z' ⬝ᵥ ((Vᴴ * V) *ᵥ z') = star z ⬝ᵥ ((A₀ᴴ * A₀) *ᵥ z) := by
          simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_option]
          simp [z', A₀]
        rw [h1, h2]
      rw [hq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1mVV_psd).2 z'
  set B : Matrix s s ℂ := cfc Real.sqrt (1 - A₀ᴴ * A₀)
  obtain ⟨hB_herm, hBB⟩ := cfc_sqrt_mul_self hQ_psd
  have hne_c : Nonempty c := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct]
    rw [hψ_unit] at htr; exact one_ne_zero htr
  let x₀ : c := Classical.arbitrary c
  let e₀ : c → ℂ := Pi.single x₀ 1
  have he₀_unit : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
  let K_opt : Option s → Matrix c s ℂ := fun o =>
    match o with
    | none => A₀
    | some j => fun x y => e₀ x * B j y
  let eOpt := (Fintype.equivFin (Option s)).symm
  let T : Op s c := fun X => ∑ idx : Fin (Fintype.card (Option s)),
    K_opt (eOpt idx) * X * (K_opt (eOpt idx))ᴴ
  have hT_chan : IsChannel T := by
    refine ⟨Fintype.card (Option s), fun idx => K_opt (eOpt idx), fun _ => rfl, ?_⟩
    dsimp only
    rw [Equiv.sum_comp eOpt (fun o => (K_opt o)ᴴ * K_opt o), Fintype.sum_option]
    have hsome : ∑ j : s, (K_opt (some j))ᴴ * K_opt (some j) = 1 - A₀ᴴ * A₀ := by
      rw [← hBB]
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [K_opt, star_mul']
      have h1 : ∀ j : s, ∑ x : c, star (e₀ x) * star (B j y₁) * (e₀ x * B j y₂) =
          B y₁ j * B j y₂ := by
        intro j
        have hBy : star (B j y₁) = B y₁ j := by
          have := congr_fun (congr_fun hB_herm.eq y₁) j
          simpa [Matrix.conjTranspose_apply] using this
        calc ∑ x : c, star (e₀ x) * star (B j y₁) * (e₀ x * B j y₂)
            = (star e₀ ⬝ᵥ e₀) * (star (B j y₁) * B j y₂) := by
              simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = B y₁ j * B j y₂ := by rw [he₀_unit, one_mul, hBy]
      exact Finset.sum_congr rfl fun j _ => h1 j
    rw [hsome]
    change A₀ᴴ * A₀ + (1 - A₀ᴴ * A₀) = 1
    abel
  refine ⟨T, hT_chan, ?_⟩
  have hT_exp : expect ψ (idTensor s T ρ_out) =
      ∑ o : Option s, expect ψ ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt o)) * ρ_out *
        (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt o))ᴴ) := by
    have hid : idTensor s T ρ_out = ∑ o : Option s,
        (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt o)) * ρ_out *
          (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt o))ᴴ := by
      ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
      let Rblk : Matrix s s ℂ := fun u v => ρ_out (r₁, u) (r₂, v)
      change (∑ idx, K_opt (eOpt idx) * Rblk * (K_opt (eOpt idx))ᴴ) x₁ x₂ = _
      rw [Matrix.sum_apply, Equiv.sum_comp eOpt (fun o => (K_opt o * Rblk * (K_opt o)ᴴ) x₁ x₂),
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Rblk]
      symm
      rw [Finset.sum_eq_single r₂]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.sum_eq_single r₁]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    rw [hid]
    unfold expect
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [hT_exp, Fintype.sum_option]
  have hsome_nn : 0 ≤ ∑ j : s, expect ψ ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt (some j))) *
      ρ_out * (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt (some j)))ᴴ) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hpsd : ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt (some j))) * ρ_out *
        (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt (some j)))ᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using
        hρ_out_dens.1.conjTranspose_mul_mul_same (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt (some j)))ᴴ
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ψ)).1
  have hnone_eq : expect ψ ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt none)) * ρ_out *
      (kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K_opt none))ᴴ) =
      lambdaMax hρ_out_dens.1.isHermitian ^ 2 := by
    rw [← hΨ_exp]
    unfold expect
    congr 1
    have hL : star ψ ⬝ᵥ (((kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀) * ρ_out *
          (kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀)ᴴ) *ᵥ ψ) =
        ∑ r₁ : s, ∑ y₁ : s, ∑ r₂ : s, ∑ y₂ : s,
          star (Ψ (r₁, (y₁, none))) * ρ_out (r₁, y₁) (r₂, y₂) * Ψ (r₂, (y₂, none)) := by
      have hvec : (kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀)ᴴ *ᵥ ψ =
          fun p : s × s => Ψ (p.1, (p.2, none)) := by
        ext ⟨r, y⟩
        simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, one_mul, A₀]
          exact hVdag_ψ r (y, none)
        · intro r' _ hr'; simp [hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      have hquad : star ψ ⬝ᵥ (((kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀) * ρ_out *
            (kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀)ᴴ) *ᵥ ψ) =
          star ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀)ᴴ *ᵥ ψ) ⬝ᵥ
            (ρ_out *ᵥ ((kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀)ᴴ *ᵥ ψ)) := by
        set W := kroneckerMap (· * ·) (1 : Matrix s s ℂ) A₀
        set z := Wᴴ *ᵥ ψ
        have h1 : (W * ρ_out * Wᴴ) *ᵥ ψ = W *ᵥ (ρ_out *ᵥ z) := by
          simp only [z, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1]
        set v := ρ_out *ᵥ z
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, z,
          star_sum, star_mul', star_star]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      rw [hquad, hvec]
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun y₁ _ =>
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    have hR : star Ψ ⬝ᵥ
        ((Matrix.reindex (Equiv.prodAssoc s s (Option s)) (Equiv.prodAssoc s s (Option s))
          (tensorState ρ_out (Matrix.single (none : Option s) (none : Option s) 1))) *ᵥ Ψ) =
        ∑ r₁ : s, ∑ y₁ : s, ∑ r₂ : s, ∑ y₂ : s,
          star (Ψ (r₁, (y₁, none))) * ρ_out (r₁, y₁) (r₂, y₂) * Ψ (r₂, (y₂, none)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodAssoc_symm_apply, tensorState, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fintype.sum_option]
      have hs0 : Matrix.single (none : Option s) (none : Option s) (1 : ℂ) none none = 1 := by
        simp [Matrix.single]
      have hs1 : ∀ j : s, Matrix.single (none : Option s) (none : Option s) (1 : ℂ) none (some j) = 0 := by
        intro j; simp [Matrix.single]
      have hs2 : ∀ j : s, Matrix.single (none : Option s) (none : Option s) (1 : ℂ) (some j) none = 0 := by
        intro j; simp [Matrix.single]
      have hs3 : ∀ j l : s, Matrix.single (none : Option s) (none : Option s) (1 : ℂ) (some j) (some l) = 0 := by
        intro j l; simp [Matrix.single]
      simp only [hs0, hs1, hs2, hs3, mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun y₁ _ =>
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    exact hL.trans hR.symm
  linarith

end Theorem1Proof

open Theorem1Proof in
theorem solution {s a b : Type} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (N : ℕ) (hN : 1 ≤ N) (χ : Op a b) (hχ : IsChannel χ)
    (ρ : Matrix s s ℂ) (hρ : IsDensity ρ) (E : Op s (Fin N → a)) (hE : IsChannel E)
    (D : Op (Fin N → b) s) (hD : IsChannel D) (ε : ℝ)
    (hfid : 1 - ε ≤ entFidelity ρ (D ∘ tensorPow N χ ∘ E)) :
    ∃ (ρ' : Matrix (Fin N → a) (Fin N → a) ℂ) (T : Op s (Fin N → a)),
      IsDensity ρ' ∧ IsChannel T ∧
      1 - 2 * ε ≤ entFidelity ρ' (T ∘ D ∘ tensorPow N χ) ∧
      |entropy ρ - entropy ρ'| ≤ 2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card s) + 2 := by
  have hχN : IsChannel (tensorPow N χ) := isChannel_tensorPow N hχ
  have hDC : IsChannel (D ∘ tensorPow N χ) := isChannel_comp hD hχN
  have hDCE : IsChannel (D ∘ tensorPow N χ ∘ E) := isChannel_comp hD (isChannel_comp hχN hE)
  set φ : s × s → ℂ := purification ρ
  have hφ_left : ptraceLeft (proj φ) = ρ := ptraceLeft_purificationProj hρ.1
  have hφ_unit : IsUnitVec φ := by
    unfold IsUnitVec
    rw [← trace_proj φ, ← trace_ptraceLeft (proj φ), hφ_left, hρ.2]
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hE
  let v : Fin k → s × (Fin N → a) → ℂ :=
    fun i p => ∑ q : s, A i p.2 q * φ (p.1, q)
  have hidE : idTensor s E (proj φ) = ∑ i : Fin k, proj (v i) := by
    ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    let Pblk : Matrix s s ℂ := fun q₁ q₂ => proj φ (r₁, q₁) (r₂, q₂)
    change E Pblk x₁ x₂ = _
    rw [hA_eq Pblk]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Pblk, proj, vecMulVec_apply, Pi.star_apply, v, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  let p : Fin k → ℝ := fun i => (star (v i) ⬝ᵥ v i).re
  have hp_nn : ∀ i : Fin k, 0 ≤ p i := fun i => by
    simp only [p, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hp_eq_c : ∀ i : Fin k, star (v i) ⬝ᵥ v i = (p i : ℂ) := fun i => by
    have hre : (star (v i) ⬝ᵥ v i).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    exact Complex.ext rfl (by simpa using hre)
  have hp_sum : ∑ i : Fin k, p i = 1 := by
    have h1 : (∑ i : Fin k, proj (v i)).trace = 1 := by
      rw [← hidE, ← trace_ptraceRight, ptraceRight_idTensor_channel ⟨k, A, hA_eq, hA_tp⟩,
        trace_ptraceRight, trace_proj, hφ_unit]
    rw [Matrix.trace_sum] at h1
    have hre := congr_arg Complex.re h1
    simp only [trace_proj, Complex.re_sum, Complex.one_re] at hre
    exact hre
  have hid_linear : idTensor s (D ∘ tensorPow N χ) (∑ i : Fin k, proj (v i)) =
      ∑ i : Fin k, idTensor s (D ∘ tensorPow N χ) (proj (v i)) := by
    obtain ⟨m, B, hB_eq, _⟩ := hDC
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    let Sblk : Matrix (Fin N → a) (Fin N → a) ℂ := fun u w => (∑ i : Fin k, proj (v i)) (r₁, u) (r₂, w)
    let Pblk : Fin k → Matrix (Fin N → a) (Fin N → a) ℂ := fun i u w => proj (v i) (r₁, u) (r₂, w)
    have hS : Sblk = ∑ i : Fin k, Pblk i := by
      ext u w; rw [Matrix.sum_apply]; simp only [Sblk, Pblk, Matrix.sum_apply]
    rw [Matrix.sum_apply]
    change (D ∘ tensorPow N χ) Sblk s₁ s₂ = ∑ i : Fin k, (D ∘ tensorPow N χ) (Pblk i) s₁ s₂
    rw [hS, hB_eq]
    simp_rw [hB_eq, Matrix.sum_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    exact Finset.sum_comm
  have hid_smul : ∀ (c : ℂ) (Y : Matrix (s × (Fin N → a)) (s × (Fin N → a)) ℂ),
      idTensor s (D ∘ tensorPow N χ) (c • Y) = c • idTensor s (D ∘ tensorPow N χ) Y := by
    intro c Y
    obtain ⟨m, B, hB_eq, _⟩ := hDC
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    let Yblk : Matrix (Fin N → a) (Fin N → a) ℂ := fun u w => Y (r₁, u) (r₂, w)
    change (D ∘ tensorPow N χ) (c • Yblk) s₁ s₂ = c * (D ∘ tensorPow N χ) Yblk s₁ s₂
    rw [hB_eq, hB_eq]
    simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  have hv_zero : ∀ i : Fin k, p i = 0 → v i = 0 := by
    intro i hi
    have h0 : (star (v i) ⬝ᵥ v i).re = 0 := hi
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h0
    ext x
    have hterm : ∀ y, 0 ≤ (star (v i y) * v i y).re := fun y => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm y)).mp h0 x (Finset.mem_univ x)
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hx0
    exact Complex.normSq_eq_zero.mp hx0
  have hfid_sum : entFidelity ρ (D ∘ tensorPow N χ ∘ E) =
      ∑ i : Fin k, expect φ (idTensor s (D ∘ tensorPow N χ) (proj (v i))) := by
    rw [entFidelity_eq_expect_purification hρ hφ_left hDCE]
    have hcomp : D ∘ tensorPow N χ ∘ E = (D ∘ tensorPow N χ) ∘ E := rfl
    rw [hcomp, idTensor_comp, hidE, hid_linear]
    unfold expect
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  let posIdx : Finset (Fin k) := Finset.univ.filter (fun i => 0 < p i)
  have hpos_sum : ∑ i ∈ posIdx, p i = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hle : p i ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    exact le_antisymm hle (hp_nn i)
  let ψBranch : Fin k → s × (Fin N → a) → ℂ :=
    fun i => (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) • v i
  have hbranch_exp : ∀ i ∈ posIdx,
      expect φ (idTensor s (D ∘ tensorPow N χ) (proj (v i))) =
        p i * expect φ (idTensor s (D ∘ tensorPow N χ) (proj (ψBranch i))) := by
    intro i hi
    have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
    have hproj_eq : proj (v i) = (p i : ℂ) • proj (ψBranch i) := by
      ext x y
      simp only [proj, vecMulVec_apply, ψBranch, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpi)]
      have hne : (Real.sqrt (p i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpi))
      have hinv : (p i : ℂ) * (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← hsq]; push_cast; field_simp [hne]
      calc v i x * (starRingEnd ℂ) (v i y)
          = ((p i : ℂ) * (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ)) *
              (v i x * (starRingEnd ℂ) (v i y)) := by rw [hinv, one_mul]
        _ = (p i : ℂ) * (((Real.sqrt (p i))⁻¹ : ℝ) * v i x *
              (((Real.sqrt (p i))⁻¹ : ℝ) * (starRingEnd ℂ) (v i y))) := by ring
    rw [hproj_eq, hid_smul]
    unfold expect
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    simp
  have hfid_pos_sum : 1 - ε ≤ ∑ i ∈ posIdx,
      p i * expect φ (idTensor s (D ∘ tensorPow N χ) (proj (ψBranch i))) := by
    calc 1 - ε ≤ entFidelity ρ (D ∘ tensorPow N χ ∘ E) := hfid
      _ = ∑ i : Fin k, expect φ (idTensor s (D ∘ tensorPow N χ) (proj (v i))) := hfid_sum
      _ = ∑ i ∈ posIdx, expect φ (idTensor s (D ∘ tensorPow N χ) (proj (v i))) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            have hle : p i ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            have h0 : p i = 0 := le_antisymm hle (hp_nn i)
            have hv0 : proj (v i) = 0 := by rw [hv_zero i h0]; ext x y; simp [proj, vecMulVec_apply]
            have hid0 : idTensor s (D ∘ tensorPow N χ) 0 = 0 := by
              have := hid_smul 0 0; simpa using this
            rw [hv0, hid0]; unfold expect; simp
      _ = ∑ i ∈ posIdx, p i * expect φ (idTensor s (D ∘ tensorPow N χ) (proj (ψBranch i))) :=
            Finset.sum_congr rfl hbranch_exp
  have hex_i0 : ∃ i₀ ∈ posIdx,
      1 - ε ≤ expect φ (idTensor s (D ∘ tensorPow N χ) (proj (ψBranch i₀))) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i ∈ posIdx, p i * expect φ (idTensor s (D ∘ tensorPow N χ) (proj (ψBranch i))) <
        ∑ i ∈ posIdx, p i * (1 - ε) := by
      have hne : posIdx.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hpos_sum; norm_num at hpos_sum
      exact Finset.sum_lt_sum_of_nonempty hne fun i hi =>
        mul_lt_mul_of_pos_left (hall i hi) (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_mul, hpos_sum, one_mul] at hlt
    linarith
  obtain ⟨i₀, hi₀, hfid_out⟩ := hex_i0
  have hpi₀ : 0 < p i₀ := (Finset.mem_filter.mp hi₀).2
  set ψ : s × (Fin N → a) → ℂ := ψBranch i₀
  have hψ_unit : IsUnitVec ψ := by
    unfold IsUnitVec
    simp only [ψ, ψBranch, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hp_eq_c i₀, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (p i₀) : ℂ) * (Real.sqrt (p i₀) : ℂ) = (p i₀ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpi₀)]
    have hne : (Real.sqrt (p i₀) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpi₀))
    rw [← hsq]; push_cast; field_simp [hne]
  set ρ' : Matrix (Fin N → a) (Fin N → a) ℂ := ptraceLeft (proj ψ)
  have hρ'_dens : IsDensity ρ' :=
    ⟨ptraceLeft_posSemidef (proj_posSemidef ψ), by rw [trace_ptraceLeft, trace_proj, hψ_unit]⟩
  set ρ_out : Matrix (s × s) (s × s) ℂ := idTensor s (D ∘ tensorPow N χ) (proj ψ)
  have hρ_out_dens : IsDensity ρ_out := by
    refine ⟨idTensor_posSemidef hDC (proj_posSemidef ψ), ?_⟩
    rw [← trace_ptraceRight, ptraceRight_idTensor_channel hDC, trace_ptraceRight, trace_proj, hψ_unit]
  have hR_out_eq : ptraceRight ρ_out = ptraceRight (proj ψ) :=
    ptraceRight_idTensor_channel hDC (proj ψ)
  obtain ⟨Ψ, _, hΨ_pur, hΨ_exp⟩ := QCapNoEncoding.lemma_3 ρ_out hρ_out_dens
  have hH_out : ρ_out.IsHermitian := hρ_out_dens.1.isHermitian
  have hne_ss : Nonempty (s × s) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ_out.trace = 0 := by simp [Matrix.trace]
    rw [hρ_out_dens.2] at htr; exact one_ne_zero htr
  have hexp_le_lmax : expect φ ρ_out ≤ lambdaMax hH_out := by
    have hbdd : BddAbove (Set.range hH_out.eigenvalues) := Set.Finite.bddAbove (Set.finite_range _)
    have hle_sup : ∀ j : s × s, hH_out.eigenvalues j ≤ lambdaMax hH_out := fun j => le_ciSup hbdd j
    let w : s × s → ℝ := fun j => Complex.normSq (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ)
    have hw_nn : ∀ j, 0 ≤ w j := fun j => Complex.normSq_nonneg _
    have hw_sum : ∑ j : s × s, w j = 1 := by
      have h1 : ∑ j : s × s, (w j : ℂ) = star φ ⬝ᵥ φ := by
        have hU : ∑ j : s × s, proj (hH_out.eigenvectorBasis j).ofLp = 1 := by
          ext i j'
          have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH_out.eigenvectorUnitary) i) j'
          simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply] using this
        have h2 : star φ ⬝ᵥ ((∑ j : s × s, proj (hH_out.eigenvectorBasis j).ofLp) *ᵥ φ) =
            ∑ j : s × s, (w j : ℂ) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
          have hconj : star φ ⬝ᵥ (hH_out.eigenvectorBasis j).ofLp =
              star (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hns : (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) *
              (starRingEnd ℂ) (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) = (w j : ℂ) :=
            Complex.mul_conj (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ)
          rw [hconj, Complex.star_def, ← hns]
        rw [← h2, hU, Matrix.one_mulVec]
      have hre := congr_arg Complex.re h1
      rw [hφ_unit, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hexp_eq : expect φ ρ_out = ∑ j : s × s, hH_out.eigenvalues j * w j := by
      unfold expect
      conv_lhs => rw [spectral_sum hH_out]
      have h1 : star φ ⬝ᵥ ((∑ j : s × s, (hH_out.eigenvalues j : ℂ) •
            proj (hH_out.eigenvectorBasis j).ofLp) *ᵥ φ) =
          ∑ j : s × s, ((hH_out.eigenvalues j * w j : ℝ) : ℂ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mulVec, proj_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        have hconj : star φ ⬝ᵥ (hH_out.eigenvectorBasis j).ofLp =
            star (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hconj]
        have hns : (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) *
            star (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ) = (w j : ℂ) := by
          simpa [w, Complex.star_def] using Complex.mul_conj (star (hH_out.eigenvectorBasis j).ofLp ⬝ᵥ φ)
        rw [Complex.ofReal_mul, ← hns]
      rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hexp_eq]
    calc ∑ j : s × s, hH_out.eigenvalues j * w j
        ≤ ∑ j : s × s, lambdaMax hH_out * w j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle_sup j) (hw_nn j)
      _ = lambdaMax hH_out * ∑ j : s × s, w j := by rw [← Finset.mul_sum]
      _ = lambdaMax hH_out := by rw [hw_sum, mul_one]
  have hlmax_le1 : lambdaMax hH_out ≤ 1 := by
    have hsum : ∑ j : s × s, hH_out.eigenvalues j = 1 := by
      rw [sum_eigenvalues_eq_trace_re hH_out, hρ_out_dens.2]; simp
    exact ciSup_le fun j => by
      rw [← hsum]
      exact Finset.single_le_sum (fun l _ => hρ_out_dens.1.eigenvalues_nonneg l) (Finset.mem_univ j)
  have hε_nn : 0 ≤ ε := by linarith
  have h1m2ε_le : 1 - 2 * ε ≤ lambdaMax hH_out ^ 2 := by
    rcases le_or_gt (1 - ε) 0 with hle0 | hgt0
    · nlinarith [sq_nonneg (lambdaMax hH_out)]
    · have hge : 1 - ε ≤ lambdaMax hH_out := le_trans hfid_out hexp_le_lmax
      nlinarith [sq_nonneg ε]
  obtain ⟨T, hT_chan, hT_exp_ge⟩ :=
    build_post_channel ψ hψ_unit ρ_out hρ_out_dens hR_out_eq Ψ hΨ_pur hΨ_exp
  have hTDC : IsChannel (T ∘ D ∘ tensorPow N χ) := isChannel_comp hT_chan hDC
  have hfid_T : 1 - 2 * ε ≤ entFidelity ρ' (T ∘ D ∘ tensorPow N χ) := by
    rw [entFidelity_eq_expect_purification hρ'_dens rfl hTDC]
    have hcomp : T ∘ D ∘ tensorPow N χ = T ∘ (D ∘ tensorPow N χ) := rfl
    rw [hcomp, idTensor_comp]
    exact le_trans h1m2ε_le hT_exp_ge
  -- Prove entropy bound |entropy ρ - entropy ρ'| ≤ 2 √(2ε) log₂(card s) + 2
  have hS_ρ : entropy ρ = entropy (ptraceRight (proj φ)) := by
    rw [← hφ_left, entropy_ptraceLeft_eq_ptraceRight_proj φ]
  have hS_ρ' : entropy ρ' = entropy (ptraceRight ρ_out) := by
    rw [hR_out_eq]; exact entropy_ptraceLeft_eq_ptraceRight_proj ψ
  have hent_bound : |entropy ρ - entropy ρ'| ≤
      2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card s) + 2 := by
    rw [hS_ρ, hS_ρ']
    by_cases hε_lt : ε < 1 / 72
    · exact (QCapNoEncoding.lemma_2 φ hφ_unit ρ_out hρ_out_dens ε hfid_out hε_lt).2.1
    · have hne_s : Nonempty s := ⟨(Classical.arbitrary (s × s)).1⟩
      have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card s) := by
        unfold Real.logb
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := s)))
          (le_of_lt (Real.log_pos one_lt_two))
      have hRφ : IsDensity (ptraceRight (proj φ)) :=
        ⟨ptraceRight_proj_posSemidef φ, by rw [trace_ptraceRight, trace_proj, hφ_unit]⟩
      have hR_out : IsDensity (ptraceRight ρ_out) :=
        ⟨ptraceRight_posSemidef hρ_out_dens.1, by rw [trace_ptraceRight, hρ_out_dens.2]⟩
      have hafw := afw_continuity_le_two hRφ hR_out
      have hT_le : traceAbs (ptraceRight (proj φ) - ptraceRight ρ_out) / 2 ≤ Real.sqrt (2 * ε) := by
        have hsub : ptraceRight (proj φ) - ptraceRight ρ_out = ptraceRight (proj φ - ρ_out) := by
          ext i j; simp [ptraceRight, Finset.sum_sub_distrib]
        rw [hsub]
        have h1 := traceAbs_ptraceRight_le ((proj_isHermitian φ).sub hH_out)
        have h2 := traceAbs_proj_sub_density_le hφ_unit hρ_out_dens
        have h3 : Real.sqrt (2 * (1 - expect φ ρ_out)) ≤ Real.sqrt (2 * ε) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hsqrt_le : Real.sqrt (2 * ε) ≤ 2 * Real.sqrt (2 * ε) := by
        linarith [Real.sqrt_nonneg (2 * ε)]
      have hmul : (traceAbs (ptraceRight (proj φ) - ptraceRight ρ_out) / 2) *
            Real.logb 2 (Fintype.card s) ≤
          2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card s) :=
        mul_le_mul_of_nonneg_right (le_trans hT_le hsqrt_le) hlog_nn
      linarith
  exact ⟨ρ', T, hρ'_dens, hT_chan, hfid_T, hent_bound⟩
