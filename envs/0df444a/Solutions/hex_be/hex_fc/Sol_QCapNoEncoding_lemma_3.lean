-- Prove2me | solution 1 for QCapNoEncoding.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:58:24.117889+00:00
-- url     : https://prove2.me/submissions/d116dc29-b1d1-4342-be9d-daa233a869d1

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Lemma3Proof

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  · have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
        star_sum, star_mul', Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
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
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma eigenvector_isUnit {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k : ι) :
    IsUnitVec (hM.eigenvectorBasis k).ofLp := by
  unfold IsUnitVec
  have hnorm := hM.eigenvectorBasis.orthonormal.1 k
  have hinner : @inner ℂ _ _ (hM.eigenvectorBasis k) (hM.eigenvectorBasis k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
  exact hinner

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
            = ∑ a₁ : α, ∑ b : β, ∑ a₂ : α, star (x a₁) * (R (a₁, b) (a₂, b) * x a₂) := by
                refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          _ = ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (x a₁) * (R (a₁, b) (a₂, b) * x a₂) :=
                Finset.sum_comm
          _ = ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (x a₁) * R (a₁, b) (a₂, b) * x a₂ := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a₁ _ =>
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
    refine Finset.sum_nonneg fun b _ => ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _

private lemma trace_ptraceRight {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (R : Matrix (α × β) (α × β) ℂ) :
    (ptraceRight R).trace = R.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceRight, Fintype.sum_prod_type]

private lemma sum_eigenvalues_eq_trace_re {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∑ k : ι, hM.eigenvalues k = M.trace.re := by
  have htr := hM.trace_eq_sum_eigenvalues
  rw [htr]
  simp

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

end Lemma3Proof

open Lemma3Proof in
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsDensity ρ) :
    ∃ Ψ : α × (β × Option α) → ℂ, IsUnitVec Ψ ∧ ptraceRight (proj Ψ) = ptraceRight ρ ∧
      expect Ψ (Matrix.reindex (Equiv.prodAssoc α β (Option α)) (Equiv.prodAssoc α β (Option α))
        (tensorState ρ (Matrix.single (none : Option α) none 1))) =
        lambdaMax hρ.1.isHermitian ^ 2 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hne : Nonempty (α × β) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr
    exact one_ne_zero htr
  have hneβ : Nonempty β := ⟨(Classical.arbitrary (α × β)).2⟩
  let b₀ : β := Classical.arbitrary β
  have hne_univ : (Finset.univ : Finset (α × β)).Nonempty := Finset.univ_nonempty
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne_univ
  have hlam_eq : lambdaMax hH = hH.eigenvalues k₀ := by
    unfold lambdaMax
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun k => hk₀ k (Finset.mem_univ k))
      (fun w hw => ⟨k₀, hw⟩)
  set lam : ℝ := lambdaMax hH
  have hlam_nn : 0 ≤ lam := by
    rw [hlam_eq]
    exact hρ.1.eigenvalues_nonneg k₀
  set φ : α × β → ℂ := (hH.eigenvectorBasis k₀).ofLp
  have hφ_unit : star φ ⬝ᵥ φ = 1 := eigenvector_isUnit hH k₀
  have hρ_φ : ρ *ᵥ φ = (lam : ℂ) • φ := by
    rw [hlam_eq]
    simpa [φ, Complex.real_smul] using hH.mulVec_eigenvectorBasis k₀
  set R : Matrix (α × β) (α × β) ℂ :=
    ∑ k ∈ Finset.univ.erase k₀, (hH.eigenvalues k : ℂ) • proj (hH.eigenvectorBasis k).ofLp
  have hρ_decomp : ρ = (lam : ℂ) • proj φ + R := by
    rw [spectral_sum hH, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hlam_eq]
  have hR_psd : R.PosSemidef := by
    refine posSemidef_sum _ _ fun k _ => ?_
    have hnn : 0 ≤ hH.eigenvalues k := hρ.1.eigenvalues_nonneg k
    have hsmul : ((hH.eigenvalues k : ℂ) • proj (hH.eigenvectorBasis k).ofLp) =
        (hH.eigenvalues k : ℝ) • proj (hH.eigenvectorBasis k).ofLp := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (proj_posSemidef _).smul hnn
  have hR_tr : R.trace = ((1 - lam : ℝ) : ℂ) := by
    have h1 : ρ.trace = ((lam : ℂ) • proj φ + R).trace := congr_arg Matrix.trace hρ_decomp
    rw [hρ.2, Matrix.trace_add, Matrix.trace_smul, trace_proj, hφ_unit] at h1
    simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one] at h1 ⊢
    linear_combination -h1
  set σ : Matrix α α ℂ := ptraceRight R
  have hσ_psd : σ.PosSemidef := ptraceRight_posSemidef hR_psd
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  have hσ_tr : σ.trace = ((1 - lam : ℝ) : ℂ) := by
    rw [trace_ptraceRight, hR_tr]
  have hσ_eig_nn : ∀ i : α, 0 ≤ hσH.eigenvalues i := fun i => hσ_psd.eigenvalues_nonneg i
  have hσ_eig_sum : ∑ i : α, hσH.eigenvalues i = 1 - lam := by
    rw [sum_eigenvalues_eq_trace_re hσH, hσ_tr, Complex.ofReal_re]
  let u : α → α → ℂ := fun i => (hσH.eigenvectorBasis i).ofLp
  have hu_unit : ∀ i : α, star (u i) ⬝ᵥ u i = 1 := fun i => eigenvector_isUnit hσH i
  have hσ_spec : σ = ∑ i : α, (hσH.eigenvalues i : ℂ) • proj (u i) := spectral_sum hσH
  let Ψ : α × (β × Option α) → ℂ := fun p =>
    match p.2.2 with
    | none => (Real.sqrt lam : ℂ) * φ (p.1, p.2.1)
    | some i => if p.2.1 = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i p.1 else 0
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · -- 1. IsUnitVec Ψ
    unfold IsUnitVec
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_option, Ψ]
    have hnone : ∑ a : α, ∑ b : β,
        star ((Real.sqrt lam : ℂ) * φ (a, b)) * ((Real.sqrt lam : ℂ) * φ (a, b)) = (lam : ℂ) := by
      have hsq : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam_nn]
      calc ∑ a : α, ∑ b : β,
            star ((Real.sqrt lam : ℂ) * φ (a, b)) * ((Real.sqrt lam : ℂ) * φ (a, b))
          = (lam : ℂ) * ∑ a : α, ∑ b : β, star (φ (a, b)) * φ (a, b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [← hsq]; ring
        _ = (lam : ℂ) * (star φ ⬝ᵥ φ) := by
              simp [dotProduct, Fintype.sum_prod_type]
        _ = (lam : ℂ) := by rw [hφ_unit, mul_one]
    have hsome : ∑ a : α, ∑ b : β, ∑ i : α,
        star (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0) *
          (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0) =
        ((1 - lam : ℝ) : ℂ) := by
      trans ∑ i : α, (hσH.eigenvalues i : ℂ) * (star (u i) ⬝ᵥ u i)
      · calc ∑ a : α, ∑ b : β, ∑ i : α,
              star (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0) *
                (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0)
            = ∑ a : α, ∑ i : α,
                star ((Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a) *
                  ((Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_eq_single b₀]
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ b₀) h
          _ = ∑ i : α, ∑ a : α,
                (hσH.eigenvalues i : ℂ) * (star (u i a) * u i a) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun a _ => ?_
                have hsq : (Real.sqrt (hσH.eigenvalues i) : ℂ) *
                    (Real.sqrt (hσH.eigenvalues i) : ℂ) = (hσH.eigenvalues i : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ_eig_nn i)]
                simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
                rw [← hsq]; ring
          _ = ∑ i : α, (hσH.eigenvalues i : ℂ) * (star (u i) ⬝ᵥ u i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum]; rfl
      · simp_rw [hu_unit, mul_one, ← Complex.ofReal_sum, hσ_eig_sum]
    have hsplit : ∀ a : α, ∑ b : β,
        (star ((Real.sqrt lam : ℂ) * φ (a, b)) * ((Real.sqrt lam : ℂ) * φ (a, b)) +
          ∑ i : α,
            star (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0) *
              (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0)) =
        (∑ b : β, star ((Real.sqrt lam : ℂ) * φ (a, b)) * ((Real.sqrt lam : ℂ) * φ (a, b))) +
        (∑ b : β, ∑ i : α,
            star (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0) *
              (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a else 0)) :=
      fun a => Finset.sum_add_distrib
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hnone, hsome]
    simp
  · -- 2. ptraceRight (proj Ψ) = ptraceRight ρ
    ext a₁ a₂
    simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type,
      Fintype.sum_option, Ψ]
    rw [Finset.sum_add_distrib]
    have hnone : ∑ b : β,
        ((Real.sqrt lam : ℂ) * φ (a₁, b)) * star ((Real.sqrt lam : ℂ) * φ (a₂, b)) =
        (lam : ℂ) * ∑ b : β, φ (a₁, b) * star (φ (a₂, b)) := by
      have hsq : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam_nn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq]; ring
    have hsome : ∑ b : β, ∑ i : α,
        (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a₁ else 0) *
          star (if b = b₀ then (Real.sqrt (hσH.eigenvalues i) : ℂ) * u i a₂ else 0) =
        σ a₁ a₂ := by
      rw [Finset.sum_eq_single b₀]
      · simp only [↓reduceIte]
        have hσ_entry : σ a₁ a₂ = ∑ i : α, (hσH.eigenvalues i : ℂ) * (u i a₁ * star (u i a₂)) := by
          have := congr_fun (congr_fun hσ_spec a₁) a₂
          simpa [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
            smul_eq_mul] using this
        rw [hσ_entry]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : (Real.sqrt (hσH.eigenvalues i) : ℂ) *
            (Real.sqrt (hσH.eigenvalues i) : ℂ) = (hσH.eigenvalues i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ_eig_nn i)]
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [← hsq]; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    rw [hnone, hsome]
    have hρ_entry : ∀ b : β, ρ (a₁, b) (a₂, b) =
        (lam : ℂ) * (φ (a₁, b) * star (φ (a₂, b))) + R (a₁, b) (a₂, b) := by
      intro b
      have := congr_fun (congr_fun hρ_decomp (a₁, b)) (a₂, b)
      simpa [proj, vecMulVec_apply, Pi.star_apply] using this
    simp_rw [hρ_entry]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  · -- 3. expect Ψ ... = lam ^ 2
    unfold expect
    have hval : star Ψ ⬝ᵥ
        ((Matrix.reindex (Equiv.prodAssoc α β (Option α)) (Equiv.prodAssoc α β (Option α))
          (tensorState ρ (Matrix.single (none : Option α) none 1))) *ᵥ Ψ) =
        ((lam ^ 2 : ℝ) : ℂ) := by
      have hsq : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam_nn]
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodAssoc_symm_apply, tensorState, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fintype.sum_option]
      have hs0 : Matrix.single (none : Option α) (none : Option α) (1 : ℂ) none none = 1 := by
        simp [Matrix.single]
      have hs1 : ∀ i : α, Matrix.single (none : Option α) (none : Option α) (1 : ℂ) none (some i) = 0 := by
        intro i; simp [Matrix.single]
      have hs2 : ∀ i : α, Matrix.single (none : Option α) (none : Option α) (1 : ℂ) (some i) none = 0 := by
        intro i; simp [Matrix.single]
      have hs3 : ∀ i j : α, Matrix.single (none : Option α) (none : Option α) (1 : ℂ) (some i) (some j) = 0 := by
        intro i j; simp [Matrix.single]
      simp only [hs0, hs1, hs2, hs3, mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      simp only [Ψ]
      calc ∑ a₁ : α, ∑ b₁ : β,
            star ((Real.sqrt lam : ℂ) * φ (a₁, b₁)) *
              ∑ a₂ : α, ∑ b₂ : β, ρ (a₁, b₁) (a₂, b₂) * ((Real.sqrt lam : ℂ) * φ (a₂, b₂))
          = (lam : ℂ) * (star φ ⬝ᵥ (ρ *ᵥ φ)) := by
              simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              refine Finset.sum_congr rfl fun b₂ _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [← hsq]; ring
        _ = (lam : ℂ) * (star φ ⬝ᵥ ((lam : ℂ) • φ)) := by rw [hρ_φ]
        _ = (lam : ℂ) * ((lam : ℂ) * (star φ ⬝ᵥ φ)) := by rw [dotProduct_smul, smul_eq_mul]
        _ = ((lam ^ 2 : ℝ) : ℂ) := by
              rw [hφ_unit, mul_one]
              push_cast; ring
    rw [hval, Complex.ofReal_re]
