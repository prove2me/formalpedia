-- Prove2me | solution 1 for QCapNoEncoding.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T17:58:22.885831+00:00
-- url     : https://prove2.me/submissions/39360186-1081-4bc3-92cd-15543212859b

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity
import Theorems.hex_88.hex_29.Thm_QCapNoEncoding_theorem_1

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Eq5Proof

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

private lemma entropy_proj_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → ℂ} (hv : IsUnitVec v) : entropy (proj v) = 0 := by
  have h1 : proj v = ∑ k ∈ (Finset.univ : Finset (Fin 1)),
      ((1 : ℝ) : ℂ) • proj ((fun _ : Fin 1 => v) k) := by
    simp
  unfold entropy
  rw [h1, cfc_of_orthonormal_expansion Finset.univ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v)
    (fun a _ b _ => by rw [Subsingleton.elim a b, if_pos rfl]; exact hv) Real.negMulLog Real.negMulLog_zero]
  simp

private lemma isChannel_id {c : Type} [Fintype c] [DecidableEq c] :
    IsChannel (id : Op c c) := by
  refine ⟨1, fun _ => 1, fun X => by simp, by simp⟩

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
    refine Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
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

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace := by
        refine Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma entFidelity_kraus {c : Type} [Fintype c] [DecidableEq c]
    {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) {F : Op c c}
    {k : ℕ} {K : Fin k → Matrix c c ℂ} (hK_eq : ∀ X, F X = ∑ i, K i * X * (K i)ᴴ)
    (hK_tp : ∑ i, (K i)ᴴ * K i = 1) :
    entFidelity ρ F = ∑ i : Fin k, Complex.normSq (K i * ρ).trace := by
  have htr : (F ρ).trace = 1 := by
    rw [isChannel_trace ⟨k, K, hK_eq, hK_tp⟩, hρ.2]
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
  have hnum : (∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c,
      ρ j l * star (ρ j' l') * F (Matrix.single j j' 1) l l') =
      ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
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
      _ = ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l' _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [Complex.star_def, Complex.mul_conj]
  unfold entFidelity
  rw [htr, Complex.one_re, div_one, hnum, ← Complex.ofReal_sum, Complex.ofReal_re]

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

private lemma entFidelity_le_one {c : Type} [Fintype c] [DecidableEq c]
    {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) {F : Op c c} (hF : IsChannel F) :
    entFidelity ρ F ≤ 1 := by
  obtain ⟨k, K, hK_eq, hK_tp⟩ := hF
  rw [entFidelity_kraus hρ hK_eq hK_tp]
  set S : Matrix c c ℂ := cfc Real.sqrt ρ
  obtain ⟨hS_herm, hSS⟩ := cfc_sqrt_mul_self hρ.1
  change S.IsHermitian at hS_herm
  change S * S = ρ at hSS
  have htrS2 : ∑ x : c, ∑ y : c, Complex.normSq (S x y) = 1 := by
    have h1 : (S * S).trace = ∑ x : c, ∑ y : c, ((Complex.normSq (S x y) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hSy : S y x = star (S x y) := by
        have := congr_fun (congr_fun hS_herm.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hSy, Complex.star_def, Complex.mul_conj]
    rw [hSS, hρ.2] at h1
    have hre := congr_arg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.symm
  have hterm : ∀ i : Fin k, Complex.normSq (K i * ρ).trace ≤ ((K i)ᴴ * K i * ρ).trace.re := by
    intro i
    have htr_eq : (K i * ρ).trace = ∑ p : c × c, (K i * S) p.1 p.2 * star (S p.1 p.2) := by
      rw [← hSS, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hSy : S y x = star (S x y) := by
        have := congr_fun (congr_fun hS_herm.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hSy]
    have hnorm_le : ‖(K i * ρ).trace‖ ≤ ∑ p : c × c, ‖(K i * S) p.1 p.2‖ * ‖S p.1 p.2‖ := by
      rw [htr_eq]
      calc ‖∑ p : c × c, (K i * S) p.1 p.2 * star (S p.1 p.2)‖
          ≤ ∑ p : c × c, ‖(K i * S) p.1 p.2 * star (S p.1 p.2)‖ := norm_sum_le _ _
        _ = ∑ p : c × c, ‖(K i * S) p.1 p.2‖ * ‖S p.1 p.2‖ := by
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    have hsq_le : Complex.normSq (K i * ρ).trace ≤
        (∑ p : c × c, ‖(K i * S) p.1 p.2‖ ^ 2) * (∑ p : c × c, ‖S p.1 p.2‖ ^ 2) := by
      rw [← Complex.sq_norm]
      calc ‖(K i * ρ).trace‖ ^ 2
          ≤ (∑ p : c × c, ‖(K i * S) p.1 p.2‖ * ‖S p.1 p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑ p : c × c, ‖(K i * S) p.1 p.2‖ ^ 2) * (∑ p : c × c, ‖S p.1 p.2‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hS_sum : ∑ p : c × c, ‖S p.1 p.2‖ ^ 2 = 1 := by
      simp_rw [Complex.sq_norm, Fintype.sum_prod_type]
      exact htrS2
    have hKS_sum : ∑ p : c × c, ‖(K i * S) p.1 p.2‖ ^ 2 = ((K i)ᴴ * K i * ρ).trace.re := by
      have h1 : (S * ((K i)ᴴ * K i) * S).trace =
          ∑ p : c × c, ((Complex.normSq ((K i * S) p.1 p.2) : ℝ) : ℂ) := by
        have hmul : S * ((K i)ᴴ * K i) * S = (K i * S)ᴴ * (K i * S) := by
          rw [Matrix.conjTranspose_mul, hS_herm.eq]; simp [Matrix.mul_assoc]
        rw [hmul]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hcyc : (S * ((K i)ᴴ * K i) * S).trace = ((K i)ᴴ * K i * ρ).trace := by
        calc (S * ((K i)ᴴ * K i) * S).trace
            = (S * (S * ((K i)ᴴ * K i))).trace := by rw [Matrix.trace_mul_comm]
          _ = ((S * S) * ((K i)ᴴ * K i)).trace := by rw [Matrix.mul_assoc]
          _ = (ρ * ((K i)ᴴ * K i)).trace := by rw [hSS]
          _ = ((K i)ᴴ * K i * ρ).trace := Matrix.trace_mul_comm _ _
      rw [hcyc] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      simp_rw [Complex.sq_norm]
      exact hre.symm
    rw [hS_sum, hKS_sum, mul_one] at hsq_le
    exact hsq_le
  calc ∑ i : Fin k, Complex.normSq (K i * ρ).trace
      ≤ ∑ i : Fin k, ((K i)ᴴ * K i * ρ).trace.re := Finset.sum_le_sum fun i _ => hterm i
    _ = ((∑ i : Fin k, (K i)ᴴ * K i) * ρ).trace.re := by
        rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    _ = 1 := by rw [hK_tp, Matrix.one_mul, hρ.2, Complex.one_re]

/-! ### Eigenbasis interpolation lemma -/

private lemma eigenbasis_interpolate {c : Type} [Fintype c] [DecidableEq c]
    {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) {Φ : Op c c} (hΦ : IsChannel Φ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hfid : 1 - δ ≤ entFidelity ρ Φ)
    {S_target : ℝ} (hS0 : 0 ≤ S_target) (hS1 : S_target ≤ entropy ρ) :
    ∃ σ : Matrix c c ℂ, IsDensity σ ∧ entropy σ = S_target ∧ 1 - 2 * δ ≤ entFidelity σ Φ := by
  obtain ⟨m, K, hK_eq, hK_tp⟩ := hΦ
  have hH := hρ.1.isHermitian
  let v : c → c → ℂ := fun j => (hH.eigenvectorBasis j).ofLp
  let lam : c → ℝ := hH.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j => hρ.1.eigenvalues_nonneg j
  have hlam_sum : ∑ j : c, lam j = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  let u : Fin m → ℂ := fun i => (K i * ρ).trace
  let w : c → Fin m → ℂ := fun j i => (K i * proj (v j)).trace
  have hu_eq : ∀ i : Fin m, u i = ∑ j : c, (lam j : ℂ) * w j i := by
    intro i
    simp only [u, w]
    conv_lhs => rw [spectral_sum hH]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsum_re : ∑ j : c, lam j * (∑ i : Fin m, (star (u i) * w j i).re) = entFidelity ρ Φ := by
    rw [entFidelity_kraus hρ hK_eq hK_tp]
    have h1 : ∑ j : c, ((lam j : ℝ) : ℂ) * (∑ i : Fin m, star (u i) * w j i) =
        ∑ i : Fin m, ((Complex.normSq (u i) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfactor : ∑ j : c, (lam j : ℂ) * (star (u i) * w j i) =
          star (u i) * ∑ j : c, (lam j : ℂ) * w j i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, ← hu_eq i, mul_comm, Complex.star_def, Complex.mul_conj]
    have hre := congr_arg Complex.re h1
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    exact hre
  -- Pick j₀ such that 1 - δ ≤ ∑ i, (star (u i) * w j₀ i).re
  have hex_j0 : ∃ j₀ : c, 1 - δ ≤ ∑ i : Fin m, (star (u i) * w j₀ i).re := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset c).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hlam_sum; norm_num at hlam_sum
    have hle : ∑ j : c, lam j * (∑ i : Fin m, (star (u i) * w j i).re) <
        ∑ j : c, lam j * (1 - δ) := by
      have hex_pos : ∃ j : c, 0 < lam j := by
        by_contra h0; push Not at h0
        have hall0 : ∑ j : c, lam j = 0 :=
          Finset.sum_eq_zero fun j _ => le_antisymm (h0 j) (hlam_nn j)
        linarith
      obtain ⟨jp, hjp⟩ := hex_pos
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (le_of_lt (hall j)) (hlam_nn j))
        ⟨jp, Finset.mem_univ jp, mul_lt_mul_of_pos_left (hall jp) hjp⟩
    rw [← Finset.sum_mul, hlam_sum, one_mul] at hle
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have hvj₀_unit : IsUnitVec (v j₀) := by
    unfold IsUnitVec; simpa [v] using eigenvector_orthonormal hH j₀ j₀
  have hproj_dens : IsDensity (proj (v j₀)) :=
    ⟨proj_posSemidef _, by rw [trace_proj, hvj₀_unit]⟩
  have hu_le1 : ∑ i : Fin m, Complex.normSq (u i) ≤ 1 := by
    rw [← entFidelity_kraus hρ hK_eq hK_tp]
    exact entFidelity_le_one hρ ⟨m, K, hK_eq, hK_tp⟩
  have hw_ge : 1 - 2 * δ ≤ ∑ i : Fin m, Complex.normSq (w j₀ i) := by
    have hcs : (∑ i : Fin m, (star (u i) * w j₀ i).re) ^ 2 ≤
        (∑ i : Fin m, Complex.normSq (u i)) * (∑ i : Fin m, Complex.normSq (w j₀ i)) := by
      have hre_le : ∑ i : Fin m, (star (u i) * w j₀ i).re ≤
          ∑ i : Fin m, ‖u i‖ * ‖w j₀ i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (star (u i) * w j₀ i).re ≤ ‖star (u i) * w j₀ i‖ := Complex.re_le_norm _
          _ = ‖u i‖ * ‖w j₀ i‖ := by rw [norm_mul, norm_star]
      have hnn : 0 ≤ ∑ i : Fin m, (star (u i) * w j₀ i).re := by linarith
      calc (∑ i : Fin m, (star (u i) * w j₀ i).re) ^ 2
          ≤ (∑ i : Fin m, ‖u i‖ * ‖w j₀ i‖) ^ 2 := pow_le_pow_left₀ hnn hre_le 2
        _ ≤ (∑ i : Fin m, ‖u i‖ ^ 2) * (∑ i : Fin m, ‖w j₀ i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ i : Fin m, Complex.normSq (u i)) * (∑ i : Fin m, Complex.normSq (w j₀ i)) := by
            simp_rw [Complex.sq_norm]
    have hnn_w : 0 ≤ ∑ i : Fin m, Complex.normSq (w j₀ i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have h1m_sq : (1 - δ) ^ 2 ≤ (∑ i : Fin m, (star (u i) * w j₀ i).re) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hj₀ 2
    nlinarith [sq_nonneg δ]
  -- Define 1-parameter family σ t = (1 - t) • ρ + t • proj (v j₀)
  let μ : ℝ → c → ℝ := fun t j => if j = j₀ then (1 - t) * lam j₀ + t else (1 - t) * lam j
  let σ : ℝ → Matrix c c ℂ := fun t => ((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • proj (v j₀)
  have hσ_decomp : ∀ t : ℝ, σ t = ∑ j : c, (μ t j : ℂ) • proj (v j) := by
    intro t
    simp only [σ]
    conv_lhs => rw [spectral_sum hH]
    rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : (((1 - t : ℝ) : ℂ) • ((lam j₀ : ℂ) • proj (v j₀)) +
        ∑ x ∈ Finset.univ.erase j₀, ((1 - t : ℝ) : ℂ) • ((lam x : ℂ) • proj (v x))) +
        (t : ℂ) • proj (v j₀) =
        (((1 - t : ℝ) : ℂ) * (lam j₀ : ℂ) + (t : ℂ)) • proj (v j₀) +
        ∑ x ∈ Finset.univ.erase j₀, (((1 - t : ℝ) : ℂ) * (lam x : ℂ)) • proj (v x) := by
      simp only [smul_smul, add_smul]; abel
    rw [h1]
    congr 1
    · simp [μ]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [μ, hne]
  have hσ_ent : ∀ t : ℝ, entropy (σ t) = (∑ j : c, Real.negMulLog (μ t j)) / Real.log 2 := by
    intro t
    unfold entropy
    rw [hσ_decomp t, cfc_of_orthonormal_expansion Finset.univ (μ t) v
      (fun k _ l _ => eigenvector_orthonormal hH k l) Real.negMulLog Real.negMulLog_zero,
      Matrix.trace_sum]
    have htr : ∑ j : c, ((Real.negMulLog (μ t j) : ℂ) • proj (v j)).trace =
        ((∑ j : c, Real.negMulLog (μ t j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hH j j]; simp
    rw [htr, Complex.ofReal_re]
  have hcont : Continuous (fun t : ℝ => entropy (σ t)) := by
    have heq : (fun t : ℝ => entropy (σ t)) =
        fun t : ℝ => (∑ j : c, Real.negMulLog (μ t j)) / Real.log 2 := funext hσ_ent
    rw [heq]
    refine Continuous.div_const ?_ _
    refine continuous_finsetSum _ fun j _ => Real.continuous_negMulLog.comp ?_
    by_cases hj : j = j₀
    · simp only [μ, hj, ↓reduceIte]; fun_prop
    · simp only [μ, hj, ↓reduceIte]; fun_prop
  have hσ0 : entropy (σ 0) = entropy ρ := by simp [σ]
  have hσ1 : entropy (σ 1) = 0 := by
    have : σ 1 = proj (v j₀) := by simp [σ]
    rw [this, entropy_proj_unit hvj₀_unit]
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) (by norm_num) hcont.continuousOn
  have hmem : S_target ∈ Set.Icc (entropy (σ 1)) (entropy (σ 0)) := by
    rw [hσ0, hσ1]; exact ⟨hS0, hS1⟩
  obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hivt hmem
  have hσt_dens : IsDensity (σ t) := by
    refine ⟨(real_smul_posSemidef hρ.1 (sub_nonneg.mpr ht1)).add
      (real_smul_posSemidef hproj_dens.1 ht0), ?_⟩
    simp only [σ, Matrix.trace_add, Matrix.trace_smul, hρ.2, hproj_dens.2, smul_eq_mul, mul_one]
    push_cast; ring
  have hσt_fid : 1 - 2 * δ ≤ entFidelity (σ t) Φ := by
    rw [entFidelity_kraus hσt_dens hK_eq hK_tp]
    have htr_lin : ∀ i : Fin m, (K i * σ t).trace =
        ((1 - t : ℝ) : ℂ) * u i + (t : ℂ) * w j₀ i := by
      intro i
      simp only [σ, u, w, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
    have hns_exp : ∀ i : Fin m, Complex.normSq ((K i * σ t).trace) =
        (1 - t) ^ 2 * Complex.normSq (u i) +
        2 * (1 - t) * t * (star (u i) * w j₀ i).re +
        t ^ 2 * Complex.normSq (w j₀ i) := by
      intro i
      rw [htr_lin i]
      have h1 : (((1 - t : ℝ) : ℂ) * u i + (t : ℂ) * w j₀ i) *
          star (((1 - t : ℝ) : ℂ) * u i + (t : ℂ) * w j₀ i) =
          (((1 - t) ^ 2 * Complex.normSq (u i) +
            2 * (1 - t) * t * (star (u i) * w j₀ i).re +
            t ^ 2 * Complex.normSq (w j₀ i) : ℝ) : ℂ) := by
        have hnu : u i * (starRingEnd ℂ) (u i) = (Complex.normSq (u i) : ℂ) := Complex.mul_conj _
        have hnw : w j₀ i * (starRingEnd ℂ) (w j₀ i) = (Complex.normSq (w j₀ i) : ℂ) := Complex.mul_conj _
        have hre2 : (starRingEnd ℂ) (u i) * w j₀ i + u i * (starRingEnd ℂ) (w j₀ i) =
            ((2 * (star (u i) * w j₀ i).re : ℝ) : ℂ) := by
          have hadd := Complex.add_conj ((starRingEnd ℂ) (u i) * w j₀ i)
          simp only [map_mul, Complex.conj_conj] at hadd
          simpa [Complex.star_def, mul_comm] using hadd
        have hstar : star (((1 - t : ℝ) : ℂ) * u i + (t : ℂ) * w j₀ i) =
            ((1 - t : ℝ) : ℂ) * (starRingEnd ℂ) (u i) + (t : ℂ) * (starRingEnd ℂ) (w j₀ i) := by
          simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [hstar]
        calc (((1 - t : ℝ) : ℂ) * u i + (t : ℂ) * w j₀ i) *
              (((1 - t : ℝ) : ℂ) * (starRingEnd ℂ) (u i) + (t : ℂ) * (starRingEnd ℂ) (w j₀ i))
            = ((1 - t : ℝ) : ℂ) ^ 2 * (u i * (starRingEnd ℂ) (u i)) +
              ((1 - t : ℝ) : ℂ) * (t : ℂ) * ((starRingEnd ℂ) (u i) * w j₀ i + u i * (starRingEnd ℂ) (w j₀ i)) +
              (t : ℂ) ^ 2 * (w j₀ i * (starRingEnd ℂ) (w j₀ i)) := by ring
          _ = _ := by rw [hnu, hnw, hre2]; push_cast; ring
      have hre := congr_arg Complex.re h1
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    simp_rw [hns_exp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hu_ge : 1 - 2 * δ ≤ ∑ i : Fin m, Complex.normSq (u i) := by
      rw [← entFidelity_kraus hρ hK_eq hK_tp]; linarith
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h1 : (1 - t) ^ 2 * (1 - 2 * δ) ≤ (1 - t) ^ 2 * ∑ i : Fin m, Complex.normSq (u i) :=
      mul_le_mul_of_nonneg_left hu_ge (sq_nonneg _)
    have h2 : 2 * (1 - t) * t * (1 - 2 * δ) ≤ 2 * (1 - t) * t * ∑ i : Fin m, (star (u i) * w j₀ i).re :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : t ^ 2 * (1 - 2 * δ) ≤ t ^ 2 * ∑ i : Fin m, Complex.normSq (w j₀ i) :=
      mul_le_mul_of_nonneg_left hw_ge (sq_nonneg _)
    nlinarith
  exact ⟨σ t, hσt_dens, ht_eq, hσt_fid⟩

/-! ### Tensor-power amplification -/

private lemma bernoulli_pow {k : ℕ} {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [sq_nonneg x]
    linarith

private lemma negMulLog_sum_pi {c : Type} [Fintype c] [DecidableEq c]
    (lam : c → ℝ) (hsum : ∑ x : c, lam x = 1) (k : ℕ) :
    ∑ f : Fin k → c, Real.negMulLog (∏ i : Fin k, lam (f i)) =
      (k : ℝ) * ∑ x : c, Real.negMulLog (lam x) := by
  have hmul : ∀ a b : ℝ, Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp only [Real.negMulLog]; rw [Real.log_mul ha hb]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Fin (k + 1) → c) ≃ c × (Fin k → c) := Fin.consEquiv (fun _ => c) |>.symm
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hcons : ∀ (x : c) (g : Fin k → c),
        ∏ i : Fin (k + 1), lam (e.symm (x, g) i) = lam x * ∏ i : Fin k, lam (g i) := by
      intro x g
      rw [Fin.prod_univ_succ]
      simp [e]
    have hprod_sum : ∑ g : Fin k → c, ∏ i : Fin k, lam (g i) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hsum]
    simp_rw [hcons, hmul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ih, hprod_sum, hsum]
    push_cast; ring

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
    [Fintype b] [DecidableEq b] (n : ℕ) {χ : Op a b} (hχ : IsChannel χ) :
    IsChannel (tensorPow n χ) := by
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eF := (Fintype.equivFin (Fin n → Fin mχ)).symm
  let A : (Fin n → Fin mχ) → Matrix (Fin n → b) (Fin n → a) ℂ :=
    fun f u v => ∏ t : Fin n, Kχ (f t) (u t) (v t)
  refine ⟨_, fun idx => A (eF idx), ?_, ?_⟩
  · intro X; dsimp only
    rw [Equiv.sum_comp eF (fun f => A f * X * (A f)ᴴ)]
    ext u v
    rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have hKs : ∀ (x y : Fin n → a) (t : Fin n),
        χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) := by
      intro x y t; rw [hKχ_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (y t)]
      · rw [Finset.sum_eq_single (x t)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have h0 : ∑ r : a, Kχ j (u t) r * (if x t = r ∧ y t = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hKs]
    have hprod : ∀ x y : Fin n → a,
        ∏ t : Fin n, ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) =
        ∑ f : Fin n → Fin mχ, (∏ t, Kχ (f t) (u t) (x t)) *
          star (∏ t, Kχ (f t) (v t) (y t)) := by
      intro x y; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x : Fin n → a, ∑ y : Fin n → a, ∑ f : Fin n → Fin mχ,
          X x y * ((∏ t, Kχ (f t) (u t) (x t)) * star (∏ t, Kχ (f t) (v t) (y t)))
        = ∑ x : Fin n → a, ∑ f : Fin n → Fin mχ, ∑ y : Fin n → a,
          X x y * ((∏ t, Kχ (f t) (u t) (x t)) * star (∏ t, Kχ (f t) (v t) (y t))) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f : Fin n → Fin mχ, ∑ x : Fin n → a, ∑ y : Fin n → a,
          X x y * ((∏ t, Kχ (f t) (u t) (x t)) * star (∏ t, Kχ (f t) (v t) (y t))) :=
          Finset.sum_comm
      _ = ∑ f : Fin n → Fin mχ, ∑ y : Fin n → a,
          (∑ x : Fin n → a, (∏ t, Kχ (f t) (u t) (x t)) * X x y) *
            star (∏ t, Kχ (f t) (v t) (y t)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
  · dsimp only
    rw [Equiv.sum_comp eF (fun f => (A f)ᴴ * A f)]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have h1 : ∀ f : Fin n → Fin mχ, ∑ u : Fin n → b,
        star (∏ t, Kχ (f t) (u t) (x t)) * (∏ t, Kχ (f t) (u t) (y t)) =
        ∏ t, ∑ u_t : b, star (Kχ (f t) u_t (x t)) * Kχ (f t) u_t (y t) := by
      intro f; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun t j => ∑ u_t : b, star (Kχ j u_t (x t)) * Kχ j u_t (y t))]
    have htp_e : ∀ t : Fin n, ∑ j : Fin mχ, ∑ u_t : b,
        star (Kχ j u_t (x t)) * Kχ j u_t (y t) = if x t = y t then 1 else 0 := by
      intro t
      have := congr_fun (congr_fun hKχ_tp (x t)) (y t)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ t : Fin n, x t ≠ y t := by
        by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

private lemma tensor_amplify {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (χ : Op a b) (hχ : IsChannel χ)
    (N k : ℕ) (_hN : 1 ≤ N) (_hk : 1 ≤ k)
    (ρ : Matrix (Fin N → a) (Fin N → a) ℂ) (hρ : IsDensity ρ)
    (E : Op (Fin N → a) (Fin N → a)) (hE : IsChannel E)
    (D : Op (Fin N → b) (Fin N → a)) (hD : IsChannel D) :
    ∃ (ρk : Matrix (Fin (k * N) → a) (Fin (k * N) → a) ℂ)
      (Ek : Op (Fin (k * N) → a) (Fin (k * N) → a))
      (Dk : Op (Fin (k * N) → b) (Fin (k * N) → a)),
      IsDensity ρk ∧ IsChannel Ek ∧ IsChannel Dk ∧
      entropy ρk = (k : ℝ) * entropy ρ ∧
      entFidelity ρk (Dk ∘ tensorPow (k * N) χ ∘ Ek) =
        (entFidelity ρ (D ∘ tensorPow N χ ∘ E)) ^ k := by
  let eIdx : Fin (k * N) ≃ Fin k × Fin N := finProdFinEquiv.symm
  let eA : (Fin (k * N) → a) ≃ (Fin k → (Fin N → a)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl a)).trans (Equiv.curry (Fin k) (Fin N) a)
  let eB : (Fin (k * N) → b) ≃ (Fin k → (Fin N → b)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl b)).trans (Equiv.curry (Fin k) (Fin N) b)
  -- Reindexed density ρk from piTensorState (fun _ : Fin k => ρ)
  let ρk : Matrix (Fin (k * N) → a) (Fin (k * N) → a) ℂ :=
    fun x y => ∏ m : Fin k, ρ (eA x m) (eA y m)
  have hH := hρ.1.isHermitian
  let v : (Fin N → a) → (Fin N → a) → ℂ := fun j => (hH.eigenvectorBasis j).ofLp
  let lam : (Fin N → a) → ℝ := hH.eigenvalues
  let lamK : (Fin k → (Fin N → a)) → ℝ := fun f => ∏ m : Fin k, lam (f m)
  let vK : (Fin k → (Fin N → a)) → ((Fin (k * N) → a) → ℂ) :=
    fun f x => ∏ m : Fin k, v (f m) (eA x m)
  have hvK_ortho : ∀ f ∈ Finset.univ, ∀ g ∈ Finset.univ,
      star (vK f) ⬝ᵥ vK g = if f = g then 1 else 0 := by
    intro f _ g _
    simp only [dotProduct, Pi.star_apply, vK]
    rw [← Equiv.sum_comp eA.symm]
    have h1 : ∀ y : Fin k → (Fin N → a),
        star (∏ m : Fin k, v (f m) (eA (eA.symm y) m)) * (∏ m : Fin k, v (g m) (eA (eA.symm y) m)) =
        ∏ m : Fin k, (star (v (f m) (y m)) * v (g m) (y m)) := by
      intro y; simp only [Equiv.apply_symm_apply, star_prod, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun m z => star (v (f m) z) * v (g m) z)]
    have heach : ∀ m : Fin k, ∑ z : Fin N → a, star (v (f m) z) * v (g m) z =
        if f m = g m then 1 else 0 := fun m => eigenvector_orthonormal hH (f m) (g m)
    simp_rw [heach]
    by_cases hfg : f = g
    · subst hfg; simp
    · rw [if_neg hfg]
      have hex : ∃ m : Fin k, f m ≠ g m := by
        by_contra h; push Not at h; exact hfg (funext h)
      obtain ⟨m, hm⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
  have hρk_decomp : ρk = ∑ f ∈ Finset.univ, (lamK f : ℂ) • proj (vK f) := by
    ext x y
    simp only [ρk, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, lamK, vK, Complex.ofReal_prod, star_prod]
    have hspec : ∀ m : Fin k, ρ (eA x m) (eA y m) =
        ∑ j : Fin N → a, (lam j : ℂ) * (v j (eA x m) * star (v j (eA y m))) := by
      intro m
      have := congr_fun (congr_fun (spectral_sum hH) (eA x m)) (eA y m)
      simpa [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, lam, v] using this
    simp_rw [hspec, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.prod_mul_distrib]
  have hlam_sum : ∑ j : Fin N → a, lam j = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hρk_dens : IsDensity ρk := by
    refine ⟨?_, ?_⟩
    · rw [hρk_decomp]
      refine posSemidef_sum Finset.univ _ fun f _ =>
        real_smul_posSemidef (proj_posSemidef _)
          (Finset.prod_nonneg fun m _ => hρ.1.eigenvalues_nonneg (f m))
    · rw [hρk_decomp, Matrix.trace_sum]
      have htr : ∑ f : Fin k → (Fin N → a), ((lamK f : ℂ) • proj (vK f)).trace =
          ((∑ f : Fin k → (Fin N → a), lamK f : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.trace_smul, trace_proj, hvK_ortho f (Finset.mem_univ f) f (Finset.mem_univ f)]
        simp
      rw [htr]
      have hsumK : ∑ f : Fin k → (Fin N → a), lamK f = 1 := by
        simp only [lamK, ← Fintype.prod_sum, hlam_sum, Finset.prod_const_one]
      rw [hsumK, Complex.ofReal_one]
  have hρk_ent : entropy ρk = (k : ℝ) * entropy ρ := by
    unfold entropy
    rw [hρk_decomp, cfc_of_orthonormal_expansion Finset.univ lamK vK hvK_ortho Real.negMulLog
      Real.negMulLog_zero, Matrix.trace_sum]
    have htr : ∑ f : Fin k → (Fin N → a), ((Real.negMulLog (lamK f) : ℂ) • proj (vK f)).trace =
        ((∑ f : Fin k → (Fin N → a), Real.negMulLog (lamK f) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Matrix.trace_smul, trace_proj, hvK_ortho f (Finset.mem_univ f) f (Finset.mem_univ f)]
      simp
    rw [htr, Complex.ofReal_re, negMulLog_sum_pi lam hlam_sum k,
      trace_cfc_eq_sum hH Real.negMulLog, ← Complex.ofReal_sum, Complex.ofReal_re]
    ring
  -- Build Kraus operators for Ek, Dk, and tensorPow (k * N) χ directly
  let liftKraus : ∀ {c₁ c₂ d₁ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
      [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
      (ec : c₁ ≃ (Fin k → c₂)) (ed : d₁ ≃ (Fin k → d₂))
      {m : ℕ} (M : Fin m → Matrix d₂ c₂ ℂ),
      (Fin k → Fin m) → Matrix d₁ c₁ ℂ :=
    fun {_ _ _ _} _ _ _ _ _ _ _ _ ec ed {_} M f u v => ∏ i : Fin k, M (f i) (ed u i) (ec v i)
  have hlift_tp : ∀ {c₁ c₂ d₁ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
      [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
      (ec : c₁ ≃ (Fin k → c₂)) (ed : d₁ ≃ (Fin k → d₂))
      {m : ℕ} (M : Fin m → Matrix d₂ c₂ ℂ),
      (∑ j : Fin m, (M j)ᴴ * M j = 1) →
      ∑ f : Fin k → Fin m, (liftKraus ec ed M f)ᴴ * liftKraus ec ed M f = 1 := by
    intro c₁ c₂ d₁ d₂ _ _ _ _ _ _ _ _ ec ed m M htp
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [liftKraus]
    have h1 : ∀ f : Fin k → Fin m, ∑ u : d₁,
        star (∏ i : Fin k, M (f i) (ed u i) (ec x i)) * (∏ i : Fin k, M (f i) (ed u i) (ec y i)) =
        ∏ i : Fin k, ∑ z : d₂, star (M (f i) z (ec x i)) * M (f i) z (ec y i) := by
      intro f
      rw [← Equiv.sum_comp ed.symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Equiv.apply_symm_apply, star_prod, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i j => ∑ z : d₂, star (M j z (ec x i)) * M j z (ec y i))]
    have htp_e : ∀ i : Fin k, ∑ j : Fin m, ∑ z : d₂, star (M j z (ec x i)) * M j z (ec y i) =
        if ec x i = ec y i then 1 else 0 := by
      intro i
      have := congr_fun (congr_fun htp (ec x i)) (ec y i)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hne : ec x ≠ ec y := fun h => hxy (ec.injective h)
      have hex : ∃ i : Fin k, ec x i ≠ ec y i := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  obtain ⟨mE, KE, hKE_eq, hKE_tp⟩ := hE
  obtain ⟨mD, KD, hKD_eq, hKD_tp⟩ := hD
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eE := (Fintype.equivFin (Fin k → Fin mE)).symm
  let eD := (Fintype.equivFin (Fin k → Fin mD)).symm
  let Ek : Op (Fin (k * N) → a) (Fin (k * N) → a) :=
    fun X => ∑ idx : Fin (Fintype.card (Fin k → Fin mE)),
      liftKraus eA eA KE (eE idx) * X * (liftKraus eA eA KE (eE idx))ᴴ
  let Dk : Op (Fin (k * N) → b) (Fin (k * N) → a) :=
    fun X => ∑ idx : Fin (Fintype.card (Fin k → Fin mD)),
      liftKraus eB eA KD (eD idx) * X * (liftKraus eB eA KD (eD idx))ᴴ
  have hEk_chan : IsChannel Ek :=
    ⟨_, _, fun _ => rfl, by
      rw [Equiv.sum_comp eE (fun f => (liftKraus eA eA KE f)ᴴ * liftKraus eA eA KE f)]
      exact hlift_tp eA eA KE hKE_tp⟩
  have hDk_chan : IsChannel Dk :=
    ⟨_, _, fun _ => rfl, by
      rw [Equiv.sum_comp eD (fun f => (liftKraus eB eA KD f)ᴴ * liftKraus eB eA KD f)]
      exact hlift_tp eB eA KD hKD_tp⟩
  -- Kraus representation of tensorPow N χ and tensorPow (k * N) χ
  let KχN : (Fin N → Fin mχ) → Matrix (Fin N → b) (Fin N → a) ℂ :=
    fun f u v => ∏ r : Fin N, Kχ (f r) (u r) (v r)
  have hKχ_single : ∀ (x y : a) (u v : b),
      χ (Matrix.single x y 1) u v = ∑ j : Fin mχ, Kχ j u x * star (Kχ j v y) := by
    intro x y u v
    rw [hKχ_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro c _ hc
      have h0 : ∑ r : a, Kχ j u r * (if x = r ∧ y = c then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hχN_kraus : ∀ X, tensorPow N χ X = ∑ f : Fin N → Fin mχ, KχN f * X * (KχN f)ᴴ := by
    intro X
    ext u v
    rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [KχN, hKχ_single]
    have hprod : ∀ x y : Fin N → a,
        ∏ r : Fin N, ∑ j : Fin mχ, Kχ j (u r) (x r) * star (Kχ j (v r) (y r)) =
        ∑ f : Fin N → Fin mχ, (∏ r : Fin N, Kχ (f r) (u r) (x r)) *
          star (∏ r : Fin N, Kχ (f r) (v r) (y r)) := by
      intro x y; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x : Fin N → a, ∑ y : Fin N → a, ∑ f : Fin N → Fin mχ,
          X x y * ((∏ r, Kχ (f r) (u r) (x r)) * star (∏ r, Kχ (f r) (v r) (y r)))
        = ∑ x : Fin N → a, ∑ f : Fin N → Fin mχ, ∑ y : Fin N → a,
          X x y * ((∏ r, Kχ (f r) (u r) (x r)) * star (∏ r, Kχ (f r) (v r) (y r))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f : Fin N → Fin mχ, ∑ x : Fin N → a, ∑ y : Fin N → a,
          X x y * ((∏ r, Kχ (f r) (u r) (x r)) * star (∏ r, Kχ (f r) (v r) (y r))) :=
            Finset.sum_comm
      _ = ∑ f : Fin N → Fin mχ, ∑ y : Fin N → a,
          (∑ x : Fin N → a, (∏ r, Kχ (f r) (u r) (x r)) * X x y) *
            star (∏ r, Kχ (f r) (v r) (y r)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
  have hχN_tp : ∑ f : Fin N → Fin mχ, (KχN f)ᴴ * KχN f = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [KχN]
    have h1 : ∀ f : Fin N → Fin mχ, ∑ u : Fin N → b,
        star (∏ r : Fin N, Kχ (f r) (u r) (x r)) * (∏ r : Fin N, Kχ (f r) (u r) (y r)) =
        ∏ r : Fin N, ∑ u_r : b, star (Kχ (f r) u_r (x r)) * Kχ (f r) u_r (y r) := by
      intro f; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun r j => ∑ u_r : b, star (Kχ j u_r (x r)) * Kχ j u_r (y r))]
    have htp_e : ∀ r : Fin N, ∑ j : Fin mχ, ∑ u_r : b, star (Kχ j u_r (x r)) * Kχ j u_r (y r) =
        if x r = y r then 1 else 0 := by
      intro r
      have := congr_fun (congr_fun hKχ_tp (x r)) (y r)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ r : Fin N, x r ≠ y r := by by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  let eχN := (Fintype.equivFin (Fin N → Fin mχ)).symm
  let KχN_fin : Fin (Fintype.card (Fin N → Fin mχ)) → Matrix (Fin N → b) (Fin N → a) ℂ :=
    fun idx => KχN (eχN idx)
  have hχkN_kraus : ∀ X, tensorPow (k * N) χ X =
      ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
        liftKraus eA eB KχN_fin f * X * (liftKraus eA eB KχN_fin f)ᴴ := by
    intro X
    ext u v
    rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [liftKraus, KχN_fin, KχN, hKχ_single]
    let eF : (Fin (k * N) → Fin mχ) ≃ (Fin k → Fin (Fintype.card (Fin N → Fin mχ))) :=
      ((Equiv.arrowCongr eIdx (Equiv.refl (Fin mχ))).trans (Equiv.curry (Fin k) (Fin N) (Fin mχ))).trans
        (Equiv.arrowCongr (Equiv.refl (Fin k)) (Fintype.equivFin (Fin N → Fin mχ)))
    have hprod : ∀ x y : Fin (k * N) → a,
        ∏ t : Fin (k * N), ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) =
        ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
          (∏ i : Fin k, ∏ r : Fin N, Kχ (eχN (f i) r) (eB u i r) (eA x i r)) *
            star (∏ i : Fin k, ∏ r : Fin N, Kχ (eχN (f i) r) (eB v i r) (eA y i r)) := by
      intro x y
      rw [Fintype.prod_sum, ← Equiv.sum_comp eF.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      have hL : ∏ t : Fin (k * N), Kχ (eF.symm f t) (u t) (x t) =
          ∏ i : Fin k, ∏ r : Fin N, Kχ (eχN (f i) r) (eB u i r) (eA x i r) := by
        rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
        have h1 : eF.symm f (eIdx.symm (i, r)) = eχN (f i) r := by
          simp [eF, eχN, Equiv.arrowCongr, Equiv.curry]
        have h2 : eB u i r = u (eIdx.symm (i, r)) := by simp [eB, Equiv.arrowCongr, Equiv.curry]
        have h3 : eA x i r = x (eIdx.symm (i, r)) := by simp [eA, Equiv.arrowCongr, Equiv.curry]
        rw [h1, h2, h3]
      have hR : ∏ t : Fin (k * N), Kχ (eF.symm f t) (v t) (y t) =
          ∏ i : Fin k, ∏ r : Fin N, Kχ (eχN (f i) r) (eB v i r) (eA y i r) := by
        rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
        have h1 : eF.symm f (eIdx.symm (i, r)) = eχN (f i) r := by
          simp [eF, eχN, Equiv.arrowCongr, Equiv.curry]
        have h2 : eB v i r = v (eIdx.symm (i, r)) := by simp [eB, Equiv.arrowCongr, Equiv.curry]
        have h3 : eA y i r = y (eIdx.symm (i, r)) := by simp [eA, Equiv.arrowCongr, Equiv.curry]
        rw [h1, h2, h3]
      rw [hL, ← star_prod, hR]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x : Fin (k * N) → a, ∑ y : Fin (k * N) → a,
          ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
          X x y * ((∏ i, ∏ r, Kχ (eχN (f i) r) (eB u i r) (eA x i r)) *
            star (∏ i, ∏ r, Kχ (eχN (f i) r) (eB v i r) (eA y i r)))
        = ∑ x : Fin (k * N) → a, ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
          ∑ y : Fin (k * N) → a,
          X x y * ((∏ i, ∏ r, Kχ (eχN (f i) r) (eB u i r) (eA x i r)) *
            star (∏ i, ∏ r, Kχ (eχN (f i) r) (eB v i r) (eA y i r))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
          ∑ x : Fin (k * N) → a, ∑ y : Fin (k * N) → a,
          X x y * ((∏ i, ∏ r, Kχ (eχN (f i) r) (eB u i r) (eA x i r)) *
            star (∏ i, ∏ r, Kχ (eχN (f i) r) (eB v i r) (eA y i r))) :=
            Finset.sum_comm
      _ = ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)), ∑ y : Fin (k * N) → a,
          (∑ x : Fin (k * N) → a, (∏ i, ∏ r, Kχ (eχN (f i) r) (eB u i r) (eA x i r)) * X x y) *
            star (∏ i, ∏ r, Kχ (eχN (f i) r) (eB v i r) (eA y i r)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
  let I₁ := Fin mD × Fin (Fintype.card (Fin N → Fin mχ)) × Fin mE
  let eI₁ := (Fintype.equivFin I₁).symm
  let Ktot : I₁ → Matrix (Fin N → a) (Fin N → a) ℂ :=
    fun t => KD t.1 * KχN_fin t.2.1 * KE t.2.2
  have hDCE_eq : ∀ X, (D ∘ tensorPow N χ ∘ E) X = ∑ t : I₁, Ktot t * X * (Ktot t)ᴴ := by
    intro X
    simp only [Function.comp_apply, hKD_eq, hχN_kraus, hKE_eq, I₁, Fintype.sum_prod_type, Ktot]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [← Equiv.sum_comp eχN (fun f => KχN f * (∑ i, KE i * X * (KE i)ᴴ) * (KχN f)ᴴ),
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i₃ _ => by
      simp [KχN_fin, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDCE_tp : ∑ t : I₁, (Ktot t)ᴴ * Ktot t = 1 := by
    simp only [I₁, Fintype.sum_prod_type, Ktot, Matrix.conjTranspose_mul]
    have hχN_fin_tp : ∑ i₂, (KχN_fin i₂)ᴴ * KχN_fin i₂ = 1 := by
      simp only [KχN_fin]
      rw [Equiv.sum_comp eχN (fun f => (KχN f)ᴴ * KχN f)]; exact hχN_tp
    calc ∑ i₁, ∑ i₂, ∑ i₃, (KE i₃)ᴴ * ((KχN_fin i₂)ᴴ * (KD i₁)ᴴ) * (KD i₁ * KχN_fin i₂ * KE i₃)
        = ∑ i₃, (KE i₃)ᴴ * (∑ i₂, (KχN_fin i₂)ᴴ * (∑ i₁, (KD i₁)ᴴ * KD i₁) * KχN_fin i₂) * KE i₃ := by
          trans ∑ i₁, ∑ i₃, ∑ i₂, (KE i₃)ᴴ * ((KχN_fin i₂)ᴴ * (KD i₁)ᴴ) * (KD i₁ * KχN_fin i₂ * KE i₃)
          · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₃ _ => ?_
          rw [Finset.sum_comm, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => by simp [Matrix.mul_assoc]
      _ = ∑ i₃, (KE i₃)ᴴ * (∑ i₂, (KχN_fin i₂)ᴴ * KχN_fin i₂) * KE i₃ := by
          refine Finset.sum_congr rfl fun i₃ _ => by
            congr 2; refine Finset.sum_congr rfl fun i₂ _ => by rw [hKD_tp, Matrix.mul_one]
      _ = 1 := by
          simp_rw [hχN_fin_tp, Matrix.mul_one]; exact hKE_tp
  let Ktot_fin : Fin (Fintype.card I₁) → Matrix (Fin N → a) (Fin N → a) ℂ := fun i => Ktot (eI₁ i)
  have hlift_mul : ∀ (fD : Fin k → Fin mD) (fχ : Fin k → Fin (Fintype.card (Fin N → Fin mχ)))
      (fE : Fin k → Fin mE),
      liftKraus eB eA KD fD * liftKraus eA eB KχN_fin fχ * liftKraus eA eA KE fE =
      liftKraus eA eA Ktot_fin (fun m => eI₁.symm (fD m, fχ m, fE m)) := by
    intro fD fχ fE
    ext x y
    have hstep1 : ∀ (z : Fin (k * N) → a),
        (liftKraus eB eA KD fD * liftKraus eA eB KχN_fin fχ) x z =
        ∏ m : Fin k, (KD (fD m) * KχN_fin (fχ m)) (eA x m) (eA z m) := by
      intro z
      simp only [Matrix.mul_apply]
      simp only [liftKraus]
      rw [← Equiv.sum_comp eB.symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]
    simp only [Matrix.mul_apply, hstep1]
    simp only [liftKraus, Ktot_fin, Equiv.apply_symm_apply, Ktot]
    rw [← Equiv.sum_comp eA.symm]
    simp only [Equiv.apply_symm_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
  let eAll := (Fintype.equivFin (Fin k → Fin (Fintype.card I₁))).symm
  have hDkχEk_eq : ∀ X, (Dk ∘ tensorPow (k * N) χ ∘ Ek) X =
      ∑ idx : Fin (Fintype.card (Fin k → Fin (Fintype.card I₁))),
        liftKraus eA eA Ktot_fin (eAll idx) * X * (liftKraus eA eA Ktot_fin (eAll idx))ᴴ := by
    intro X
    rw [Equiv.sum_comp eAll (fun f => liftKraus eA eA Ktot_fin f * X * (liftKraus eA eA Ktot_fin f)ᴴ)]
    let eTrip : (Fin k → Fin mD) × (Fin k → Fin (Fintype.card (Fin N → Fin mχ))) × (Fin k → Fin mE) ≃
        (Fin k → Fin (Fintype.card I₁)) :=
      { toFun := fun t m => eI₁.symm (t.1 m, t.2.1 m, t.2.2 m)
        invFun := fun f => (fun m => (eI₁ (f m)).1, fun m => (eI₁ (f m)).2.1, fun m => (eI₁ (f m)).2.2)
        left_inv := fun ⟨fD, fχ, fE⟩ => by simp
        right_inv := fun f => by ext m; simp }
    rw [← Equiv.sum_comp eTrip]
    simp only [Function.comp_apply, Dk, Ek, hχkN_kraus]
    rw [Equiv.sum_comp eD (fun f => liftKraus eB eA KD f * _ * (liftKraus eB eA KD f)ᴴ),
      Equiv.sum_comp eE (fun f => liftKraus eA eA KE f * X * (liftKraus eA eA KE f)ᴴ)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fD _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun fχ _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun fE _ => ?_
    have hmul := hlift_mul fD fχ fE
    simp only [eTrip, Equiv.coe_fn_mk, ← hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDkχEk_tp : ∑ idx : Fin (Fintype.card (Fin k → Fin (Fintype.card I₁))),
      (liftKraus eA eA Ktot_fin (eAll idx))ᴴ * liftKraus eA eA Ktot_fin (eAll idx) = 1 := by
    rw [Equiv.sum_comp eAll (fun f => (liftKraus eA eA Ktot_fin f)ᴴ * liftKraus eA eA Ktot_fin f)]
    refine hlift_tp eA eA Ktot_fin ?_
    simp only [Ktot_fin]
    rw [Equiv.sum_comp eI₁ (fun t => (Ktot t)ᴴ * Ktot t)]; exact hDCE_tp
  have hKtot_fin_eq : ∀ X, (D ∘ tensorPow N χ ∘ E) X = ∑ i, Ktot_fin i * X * (Ktot_fin i)ᴴ := by
    intro X; simp only [Ktot_fin]
    rw [Equiv.sum_comp eI₁ (fun t => Ktot t * X * (Ktot t)ᴴ)]; exact hDCE_eq X
  have hKtot_fin_tp : ∑ i, (Ktot_fin i)ᴴ * Ktot_fin i = 1 := by
    simp only [Ktot_fin]
    rw [Equiv.sum_comp eI₁ (fun t => (Ktot t)ᴴ * Ktot t)]; exact hDCE_tp
  have hfid_k : entFidelity ρk (Dk ∘ tensorPow (k * N) χ ∘ Ek) =
      (entFidelity ρ (D ∘ tensorPow N χ ∘ E)) ^ k := by
    rw [entFidelity_kraus hρk_dens hDkχEk_eq hDkχEk_tp,
      entFidelity_kraus hρ hKtot_fin_eq hKtot_fin_tp]
    rw [Equiv.sum_comp eAll (fun f => Complex.normSq (liftKraus eA eA Ktot_fin f * ρk).trace)]
    have htr_prod : ∀ f : Fin k → Fin (Fintype.card I₁),
        (liftKraus eA eA Ktot_fin f * ρk).trace =
        ∏ m : Fin k, (Ktot_fin (f m) * ρ).trace := by
      intro f
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      simp only [liftKraus, ρk]
      have h1 : ∀ x : Fin (k * N) → a, ∑ y : Fin (k * N) → a,
          (∏ m : Fin k, Ktot_fin (f m) (eA x m) (eA y m)) * (∏ m : Fin k, ρ (eA y m) (eA x m)) =
          ∏ m : Fin k, ∑ z : Fin N → a, Ktot_fin (f m) (eA x m) z * ρ z (eA x m) := by
        intro x
        rw [← Equiv.sum_comp eA.symm, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ => by
          simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Equiv.sum_comp eA.symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => by simp only [Equiv.apply_symm_apply]
    simp_rw [htr_prod, map_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin (Fintype.card I₁)) => Complex.normSq (Ktot_fin i * ρ).trace)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨ρk, Ek, Dk, hρk_dens, hEk_chan, hDk_chan, hρk_ent, hfid_k⟩

end Eq5Proof

open Eq5Proof in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (χ : Op a b) (hχ : IsChannel χ) :
    (QESet χ).Nonempty ∧ BddAbove (QESet χ) ∧
      (QENoEncSet χ).Nonempty ∧ BddAbove (QENoEncSet χ) ∧
      QE χ = QENoEnc χ := by
  -- 1. 0 ∈ QENoEncSet χ
  have h0_mem : (0 : ℝ) ∈ QENoEncSet χ := by
    intro ε hε
    refine ⟨1, le_refl 1, ?_⟩
    let a₀ : a := Classical.arbitrary a
    let x₀ : Fin 1 → a := fun _ => a₀
    let v₀ : (Fin 1 → a) → ℂ := Pi.single x₀ 1
    have hv₀ : IsUnitVec v₀ := by unfold IsUnitVec; simp [v₀]
    let ρ₀ : Matrix (Fin 1 → a) (Fin 1 → a) ℂ := proj v₀
    have hρ₀ : IsDensity ρ₀ := ⟨proj_posSemidef v₀, by rw [trace_proj, hv₀]⟩
    let eB := (Fintype.equivFin (Fin 1 → b)).symm
    let K : Fin (Fintype.card (Fin 1 → b)) → Matrix (Fin 1 → a) (Fin 1 → b) ℂ :=
      fun idx x y => if y = eB idx then v₀ x else 0
    let D : Op (Fin 1 → b) (Fin 1 → a) := fun X => ∑ idx, K idx * X * (K idx)ᴴ
    have hD_chan : IsChannel D := by
      refine ⟨Fintype.card (Fin 1 → b), K, fun _ => rfl, ?_⟩
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      simp only [K]
      rw [Equiv.sum_comp eB (fun y => ∑ x : Fin 1 → a, star (if y₁ = y then v₀ x else 0) * (if y₂ = y then v₀ x else 0))]
      rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte]
        by_cases h12 : y₁ = y₂
        · subst h12; simp only [↓reduceIte]
          have h1 : ∑ x : Fin 1 → a, star (v₀ x) * v₀ x = 1 := hv₀
          exact h1
        · simp [h12, Ne.symm h12]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ y₁) h
    have hD_const : ∀ X, D X = X.trace • ρ₀ := by
      intro X
      ext x₁ x₂
      simp only [D, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, ρ₀, proj, vecMulVec_apply, Pi.star_apply,
        Matrix.trace, Matrix.diag]
      simp only [K]
      rw [Equiv.sum_comp eB (fun y => ∑ j, (∑ k, (if k = y then v₀ x₁ else 0) * X k j) * star (if j = y then v₀ x₂ else 0)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single y]
        · simp; ring
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ y) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hχ1_tr : ∀ Y, (tensorPow 1 χ Y).trace = Y.trace := by
      intro Y
      obtain ⟨k, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
      let K1 : Fin k → Matrix (Fin 1 → b) (Fin 1 → a) ℂ := fun j u v => Kχ j (u 0) (v 0)
      have h1 : ∀ Z, tensorPow 1 χ Z = ∑ j : Fin k, K1 j * Z * (K1 j)ᴴ := by
        intro Z
        ext u v
        rw [tensorPow_apply]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.prod_univ_one]
        simp only [K1]
        have hK_single : ∀ x y : Fin 1 → a,
            χ (Matrix.single (x 0) (y 0) 1) (u 0) (v 0) =
            ∑ j : Fin k, Kχ j (u 0) (x 0) * star (Kχ j (v 0) (y 0)) := by
          intro x y; rw [hKχ_eq]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (y 0)]
          · rw [Finset.sum_eq_single (x 0)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c _ hc
            have h0 : ∑ r : a, Kχ j (u 0) r * (if x 0 = r ∧ y 0 = c then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hK_single, Finset.mul_sum]
        calc ∑ x : Fin 1 → a, ∑ y : Fin 1 → a, ∑ j : Fin k,
              Z x y * (Kχ j (u 0) (x 0) * star (Kχ j (v 0) (y 0)))
            = ∑ x : Fin 1 → a, ∑ j : Fin k, ∑ y : Fin 1 → a,
              Z x y * (Kχ j (u 0) (x 0) * star (Kχ j (v 0) (y 0))) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ j : Fin k, ∑ x : Fin 1 → a, ∑ y : Fin 1 → a,
              Z x y * (Kχ j (u 0) (x 0) * star (Kχ j (v 0) (y 0))) := Finset.sum_comm
          _ = ∑ j : Fin k, ∑ y : Fin 1 → a,
              (∑ x : Fin 1 → a, Kχ j (u 0) (x 0) * Z x y) * star (Kχ j (v 0) (y 0)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      have htp1 : ∑ j : Fin k, (K1 j)ᴴ * K1 j = 1 := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        simp only [K1]
        let e1b : (Fin 1 → b) ≃ b := Equiv.funUnique (Fin 1) b
        have hsum_b : ∀ j : Fin k, ∑ u : Fin 1 → b, star (Kχ j (u 0) (x 0)) * Kχ j (u 0) (y 0) =
            ∑ z : b, star (Kχ j z (x 0)) * Kχ j z (y 0) := fun j =>
          (Equiv.sum_comp e1b.symm (fun u => star (Kχ j (u 0) (x 0)) * Kχ j (u 0) (y 0))).symm
        simp_rw [hsum_b]
        have h2 : ∑ j : Fin k, ∑ z : b, star (Kχ j z (x 0)) * Kχ j z (y 0) =
            if x 0 = y 0 then 1 else 0 := by
          have := congr_fun (congr_fun hKχ_tp (x 0)) (y 0)
          simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        have h3 : (x = y) ↔ (x 0 = y 0) :=
          ⟨fun h => congr_fun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
        simpa [h3] using h2
      exact isChannel_trace ⟨k, K1, h1, htp1⟩ Y
    have hfid1 : entFidelity ρ₀ (D ∘ tensorPow 1 χ) = 1 := by
      unfold entFidelity
      simp only [Function.comp_apply, hD_const, hχ1_tr, hρ₀.2, one_smul]
      have htr_single : ∀ j j' : Fin 1 → a,
          (Matrix.single j j' (1 : ℂ)).trace = if j = j' then 1 else 0 := by
        intro j j'
        simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
        rw [Finset.sum_eq_single j]
        · simp [eq_comm]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [Matrix.smul_apply, htr_single, smul_eq_mul]
      have hnum : (∑ j : Fin 1 → a, ∑ l : Fin 1 → a, ∑ j' : Fin 1 → a, ∑ l' : Fin 1 → a,
          ρ₀ j l * star (ρ₀ j' l') * ((if j = j' then (1 : ℂ) else 0) * ρ₀ l l')) = 1 := by
        have hsimp : ∀ j l : Fin 1 → a,
            ∑ j' : Fin 1 → a, ∑ l' : Fin 1 → a,
              ρ₀ j l * star (ρ₀ j' l') * ((if j = j' then (1 : ℂ) else 0) * ρ₀ l l') =
            ∑ l' : Fin 1 → a, ρ₀ j l * star (ρ₀ j l') * ρ₀ l l' := by
          intro j l
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [hsimp, ρ₀, proj, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
        calc ∑ j : Fin 1 → a, ∑ l : Fin 1 → a, ∑ l' : Fin 1 → a,
              v₀ j * star (v₀ l) * (star (v₀ j) * v₀ l') * (v₀ l * star (v₀ l'))
            = (star v₀ ⬝ᵥ v₀) * ((star v₀ ⬝ᵥ v₀) * (star v₀ ⬝ᵥ v₀)) := by
              simp only [dotProduct, Pi.star_apply]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l' _ => by ring
          _ = 1 := by rw [hv₀]; simp
      rw [hnum, Complex.one_re, div_one]
    refine ⟨ρ₀, D, hρ₀, hD_chan, ?_, by linarith⟩
    rw [entropy_proj_unit hv₀]; simp
  -- 2. QENoEncSet χ ⊆ QESet χ
  have hsub : QENoEncSet χ ⊆ QESet χ := by
    intro q hq ε hε
    obtain ⟨N, hN, ρ, D, hρ, hD, hent, hfid⟩ := hq ε hε
    exact ⟨N, hN, ρ, id, D, hρ, isChannel_id, hD, hent, hfid⟩
  -- 3. BddAbove (QESet χ) with upper bound log₂(card a)
  have hbdd_QE : BddAbove (QESet χ) := by
    refine ⟨Real.logb 2 (Fintype.card a), ?_⟩
    intro q hq
    obtain ⟨N, hN, ρ, E, D, hρ, _, _, hent, _⟩ := hq 1 one_pos
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hle := entropy_le_logb_card hρ
    have hcard : (Fintype.card (Fin N → a) : ℝ) = (Fintype.card a : ℝ) ^ N := by
      simp
    rw [hcard, Real.logb_pow] at hle
    rw [← hent]
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hne_QENoEnc : (QENoEncSet χ).Nonempty := ⟨0, h0_mem⟩
  have hne_QE : (QESet χ).Nonempty := ⟨0, hsub h0_mem⟩
  have hbdd_QENoEnc : BddAbove (QENoEncSet χ) := hbdd_QE.mono hsub
  refine ⟨hne_QE, hbdd_QE, hne_QENoEnc, hbdd_QENoEnc, ?_⟩
  -- 4. QE χ = QENoEnc χ
  apply le_antisymm
  · -- QE χ ≤ QENoEnc χ
    refine csSup_le hne_QE fun q hq => ?_
    have hbelow : ∀ q' : ℝ, 0 ≤ q' → q' < q → q' ∈ QENoEncSet χ := by
      intro q' hq'0 hq'lt ε hε
      set δ : ℝ := q - q'
      have hδ_pos : 0 < δ := sub_pos.mpr hq'lt
      have hloga_nn : 0 ≤ Real.logb 2 (Fintype.card a) := by
        unfold Real.logb
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := a)))
          (le_of_lt (Real.log_pos one_lt_two))
      -- Choose η > 0 small enough: 4η < ε, η ≤ 1/4, and 2√(2η) log₂(card a) < δ/2
      let C : ℝ := 2 * Real.logb 2 (Fintype.card a) + 1
      have hC_pos : 0 < C := by linarith
      set η : ℝ := min (min (ε / 5) (1 / 4)) ((δ / (4 * C)) ^ 2 / 2)
      have hη_pos : 0 < η := by positivity
      have h4η_lt : 4 * η < ε := by
        have h1 : η ≤ ε / 5 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have hη_le : η ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2η_le1 : 2 * η ≤ 1 := by linarith
      have hsqrt_bound : 2 * Real.sqrt (2 * η) * Real.logb 2 (Fintype.card a) < δ / 2 := by
        have h1 : 2 * η ≤ (δ / (4 * C)) ^ 2 := by
          have := min_le_right (min (ε / 5) (1 / 4)) ((δ / (4 * C)) ^ 2 / 2)
          linarith
        have h2 : Real.sqrt (2 * η) ≤ δ / (4 * C) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / (4 * C))]
          exact Real.sqrt_le_sqrt h1
        have h3 : 2 * Real.logb 2 (Fintype.card a) < C := by simp [C]
        have h4 : 2 * Real.sqrt (2 * η) * Real.logb 2 (Fintype.card a) ≤
            (δ / (4 * C)) * (2 * Real.logb 2 (Fintype.card a)) := by
          have : 2 * Real.sqrt (2 * η) * Real.logb 2 (Fintype.card a) =
              Real.sqrt (2 * η) * (2 * Real.logb 2 (Fintype.card a)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right h2 (by linarith)
        have h5 : (δ / (4 * C)) * (2 * Real.logb 2 (Fintype.card a)) < (δ / (4 * C)) * C :=
          mul_lt_mul_of_pos_left h3 (by positivity)
        have h6 : (δ / (4 * C)) * C = δ / 4 := by field_simp [ne_of_gt hC_pos]
        linarith
      -- Choose k ≥ 1 with 2 / k < δ / 2
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / δ)
      set k : ℕ := max k₀ 1
      have hk1 : 1 ≤ k := le_max_right _ _
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2k_lt : 2 / (k : ℝ) < δ / 2 := by
        have hk_gt : 4 / δ < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_left k₀ 1)
        rw [div_lt_div_iff₀ hk_pos two_pos]
        have := (div_lt_iff₀ hδ_pos).mp hk_gt
        linarith
      -- Pick (N, ρ, E, D) from q ∈ QESet χ with ε₁ = min (η / k) (1 / 2)
      set ε₁ : ℝ := min (η / k) (1 / 2)
      have hε₁_pos : 0 < ε₁ := by positivity
      have hε₁_le1 : ε₁ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      obtain ⟨N, hN, ρ, E, D, hρ, hE, hD, hent, hfid⟩ := hq ε₁ hε₁_pos
      -- Amplify to k * N
      obtain ⟨ρk, Ek, Dk, hρk, hEk, hDk, hρk_ent, hρk_fid⟩ :=
        tensor_amplify χ hχ N k hN hk1 ρ hρ E hE D hD
      have hkN_ge1 : 1 ≤ k * N := by nlinarith
      have hkN_pos : (0 : ℝ) < (k * N : ℕ) := Nat.cast_pos.mpr (by omega)
      have hfid_k : 1 - η ≤ entFidelity ρk (Dk ∘ tensorPow (k * N) χ ∘ Ek) := by
        rw [hρk_fid]
        have h1 : (1 - ε₁) ^ k ≤ (entFidelity ρ (D ∘ tensorPow N χ ∘ E)) ^ k :=
          pow_le_pow_left₀ (by linarith) (le_of_lt hfid) k
        have h2 : 1 - (k : ℝ) * ε₁ ≤ (1 - ε₁) ^ k := bernoulli_pow (le_of_lt hε₁_pos) hε₁_le1
        have h3 : (k : ℝ) * ε₁ ≤ η := by
          have : ε₁ ≤ η / k := min_le_left _ _
          exact (le_div_iff₀' hk_pos).mp this
        linarith
      -- Apply Theorem 1 at block size M = k * N
      obtain ⟨ρ', T, hρ', hT, hfid', hent'⟩ :=
        QCapNoEncoding.theorem_1 (k * N) hkN_ge1 χ hχ ρk hρk Ek hEk Dk hDk η hfid_k
      -- Show entropy ρ' ≥ (k * N) * q'
      have hρk_rate : entropy ρk = ((k * N : ℕ) : ℝ) * q := by
        rw [hρk_ent, ← hent]
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        push_cast; field_simp [ne_of_gt hN_pos]
      have hcard_kN : Real.logb 2 (Fintype.card (Fin (k * N) → a)) =
          ((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a) := by
        have hcard : (Fintype.card (Fin (k * N) → a) : ℝ) = (Fintype.card a : ℝ) ^ (k * N) := by
          simp
        rw [hcard, Real.logb_pow]
      rw [hcard_kN] at hent'
      have hρ'_ge : ((k * N : ℕ) : ℝ) * q' ≤ entropy ρ' := by
        have hdiff : entropy ρk - entropy ρ' ≤
            2 * Real.sqrt (2 * η) * (((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a)) + 2 :=
          (abs_le.mp hent').2
        have hdiv : q - entropy ρ' / ((k * N : ℕ) : ℝ) ≤
            2 * Real.sqrt (2 * η) * Real.logb 2 (Fintype.card a) + 2 / ((k * N : ℕ) : ℝ) := by
          rw [hρk_rate] at hdiff
          have h1 := div_le_div_of_nonneg_right hdiff (le_of_lt hkN_pos)
          have hL : (((k * N : ℕ) : ℝ) * q - entropy ρ') / ((k * N : ℕ) : ℝ) =
              q - entropy ρ' / ((k * N : ℕ) : ℝ) := by
            field_simp [ne_of_gt hkN_pos]
          have hR : (2 * Real.sqrt (2 * η) * (((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a)) + 2) /
              ((k * N : ℕ) : ℝ) =
              2 * Real.sqrt (2 * η) * Real.logb 2 (Fintype.card a) + 2 / ((k * N : ℕ) : ℝ) := by
            field_simp [ne_of_gt hkN_pos]
          rwa [hL, hR] at h1
        have h2kN : 2 / ((k * N : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
          refine div_le_div_of_nonneg_left (by norm_num) hk_pos ?_
          have : k ≤ k * N := Nat.le_mul_of_pos_right k (by omega)
          exact_mod_cast this
        have hrate_ge : q' ≤ entropy ρ' / ((k * N : ℕ) : ℝ) := by linarith
        rw [mul_comm]
        exact (le_div_iff₀ hkN_pos).mp hrate_ge
      -- Interpolate ρ' down to exact entropy (k * N) * q'
      have hTDk : IsChannel (T ∘ Dk) := isChannel_comp hT hDk
      have hχkN : IsChannel (tensorPow (k * N) χ) := isChannel_tensorPow (k * N) hχ
      have hΦ : IsChannel ((T ∘ Dk) ∘ tensorPow (k * N) χ) := isChannel_comp hTDk hχkN
      have hfid'_comp : 1 - 2 * η ≤ entFidelity ρ' ((T ∘ Dk) ∘ tensorPow (k * N) χ) := hfid'
      obtain ⟨σ, hσ_dens, hσ_ent, hσ_fid⟩ :=
        eigenbasis_interpolate hρ' hΦ (by linarith) h2η_le1 hfid'_comp
          (mul_nonneg (le_of_lt hkN_pos) hq'0) hρ'_ge
      refine ⟨k * N, hkN_ge1, σ, T ∘ Dk, hσ_dens, hTDk, ?_, ?_⟩
      · rw [hσ_ent]; field_simp [ne_of_gt hkN_pos]
      · linarith
    -- Deduce q ≤ QENoEnc χ from hbelow
    by_cases hq0 : q ≤ 0
    · exact le_trans hq0 (le_csSup hbdd_QENoEnc h0_mem)
    · push Not at hq0
      by_contra hlt
      push Not at hlt
      set q' : ℝ := max 0 ((QENoEnc χ + q) / 2)
      have hq'0 : 0 ≤ q' := le_max_left _ _
      have hq'lt : q' < q := max_lt hq0 (by linarith)
      have hq'_mem : q' ∈ QENoEncSet χ := hbelow q' hq'0 hq'lt
      have hq'_le : q' ≤ QENoEnc χ := le_csSup hbdd_QENoEnc hq'_mem
      have hq'_gt : QENoEnc χ < q' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  · -- QENoEnc χ ≤ QE χ
    exact csSup_le_csSup hbdd_QE hne_QENoEnc hsub
