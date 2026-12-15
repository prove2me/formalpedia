-- Prove2me | solution 1 for PetzFisher.lemma_1_1_diagonal_form_and_order
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:22:18.792725+00:00
-- url     : https://prove2.me/submissions/8f6d7da7-059e-47a5-bfa3-c974a9345f7d

import Mathlib
import Definitions.hex_2a.hex_0e.Def_PetzFisher_JMap

open scoped Matrix ComplexOrder

open PetzFisher
open QAlgorithms.Papers.Independent.Support50.P12 (spec)

namespace PetzAux
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def Esp (D : Matrix I I ℂ) (u : ℝ) : Submodule ℂ (EuclideanSpace ℂ I) :=
  Module.End.eigenspace (Matrix.toEuclideanLin D) (u : ℂ)

lemma toCLM_Pr (D : Matrix I I ℂ) (u : ℝ) :
    Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (QAlgorithms.spectralProjector D u) =
      (Esp D u).starProjection := by
  have : (QAlgorithms.spectralProjector D u) = Matrix.toEuclideanLin.symm
      (((Esp D u).starProjection : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) : _ →ₗ[ℂ] _) := by
    unfold QAlgorithms.spectralProjector QAlgorithms.eigenProjection Esp
    simp [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  apply ContinuousLinearMap.coe_injective
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, this]
  simp


noncomputable abbrev Pr (D : Matrix I I ℂ) (u : ℝ) : Matrix I I ℂ := QAlgorithms.spectralProjector D u

lemma Pr_sq (D : Matrix I I ℂ) (u : ℝ) : Pr D u * Pr D u = Pr D u := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [map_mul, toCLM_Pr]
  exact (Submodule.isIdempotentElem_starProjection _).eq

lemma Pr_herm (D : Matrix I I ℂ) (u : ℝ) : (Pr D u)ᴴ = Pr D u := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [← Matrix.star_eq_conjTranspose, map_star, toCLM_Pr]
  exact (isSelfAdjoint_starProjection _).star_eq

lemma Pr_orth {D : Matrix I I ℂ} (hD : D.IsHermitian) {u v : ℝ} (h : u ≠ v) :
    Pr D u * Pr D v = 0 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [map_mul, toCLM_Pr, toCLM_Pr, map_zero]
  have hT : (Matrix.toEuclideanLin D).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have := hT.orthogonalFamily_eigenspaces.isOrtho (i := (u : ℂ)) (j := (v : ℂ))
    (by simpa using h)
  exact this.starProjection_comp_starProjection

lemma D_Pr (D : Matrix I I ℂ) (u : ℝ) : D * Pr D u = (u : ℂ) • Pr D u := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [map_mul, map_smul, toCLM_Pr]
  ext1 x
  have hx : (Esp D u).starProjection x ∈ Esp D u := Submodule.starProjection_apply_mem _ _
  have := (Module.End.mem_eigenspace_iff.mp hx)
  have e : ∀ y, Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) D y = Matrix.toEuclideanLin D y := by
    intro y
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
  show Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) D ((Esp D u).starProjection x) = _
  rw [e, this]; rfl


lemma spec_eq {D : Matrix I I ℂ} (hD : D.IsHermitian) :
    spec D = Finset.univ.image hD.eigenvalues := by
  simp [spec, hD]

lemma Pr_sum {D : Matrix I I ℂ} (hD : D.IsHermitian) : ∑ u ∈ spec D, Pr D u = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [map_sum, map_one]
  simp_rw [toCLM_Pr]
  ext1 x
  have hT : (Matrix.toEuclideanLin D).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have hfam : OrthogonalFamily ℂ (fun u : spec D => (Esp D u)) (fun u => (Esp D u).subtypeₗᵢ) :=
    hT.orthogonalFamily_eigenspaces.comp (f := fun u : spec D => (((u : ℝ)) : ℂ))
      (fun a b h => Subtype.ext (by simpa using h))
  have hx : x ∈ iSup (fun u : spec D => Esp D u) := by
    rw [← (hD.eigenvectorBasis).sum_repr' x]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem ⟨hD.eigenvalues k, by rw [spec_eq hD]; simp⟩ ?_
    show _ ∈ Module.End.eigenspace _ _
    rw [Module.End.mem_eigenspace_iff]
    have := hD.mulVec_eigenvectorBasis k
    apply WithLp.ofLp_injective
    simpa [Matrix.toEuclideanLin_apply] using this
  have := hfam.sum_projection_of_mem_iSup x hx
  rw [← Finset.sum_coe_sort (spec D)]
  simpa using this


noncomputable def S (D : Matrix I I ℂ) (α : ℝ → ℝ → ℝ) (B : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ u ∈ spec D, ∑ v ∈ spec D, ((α u v : ℝ) : ℂ) • (Pr D u * B * Pr D v)

lemma Pr_sq' (D : Matrix I I ℂ) (u : ℝ) (X : Matrix I I ℂ) : Pr D u * (Pr D u * X) = Pr D u * X := by
  rw [← mul_assoc, Pr_sq]

lemma Pr_orth' {D : Matrix I I ℂ} (hD : D.IsHermitian) {u v : ℝ} (h : u ≠ v) (X : Matrix I I ℂ) :
    Pr D u * (Pr D v * X) = 0 := by
  rw [← mul_assoc, Pr_orth hD h, zero_mul]

lemma sandwich {D : Matrix I I ℂ} (hD : D.IsHermitian) (β : ℝ → ℝ → ℝ) (B : Matrix I I ℂ)
    {u' v' : ℝ} (hu' : u' ∈ spec D) (hv' : v' ∈ spec D) :
    Pr D u' * S D β B * Pr D v' = ((β u' v' : ℝ) : ℂ) • (Pr D u' * B * Pr D v') := by
  unfold S
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem u' hu']
  · rw [Finset.sum_eq_single_of_mem v' hv']
    · simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Pr_sq, Pr_sq']
    · intro v _ hv
      simp [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Pr_orth hD hv]
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Pr_orth' hD (Ne.symm hu)]

lemma S_comp {D : Matrix I I ℂ} (hD : D.IsHermitian) (α β : ℝ → ℝ → ℝ) (B : Matrix I I ℂ) :
    S D α (S D β B) = S D (fun u v => α u v * β u v) B := by
  unfold S
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have := sandwich hD β B hu hv
  unfold S at this
  rw [this, smul_smul, Complex.ofReal_mul]

lemma S_one {D : Matrix I I ℂ} (hD : D.IsHermitian) (B : Matrix I I ℂ) :
    S D (fun _ _ => 1) B = B := by
  unfold S
  simp only [Complex.ofReal_one, one_smul]
  have : ∀ u, ∑ v ∈ spec D, Pr D u * B * Pr D v = Pr D u * B := by
    intro u; rw [← Finset.mul_sum, Pr_sum hD, mul_one]
  simp only [this]
  rw [← Finset.sum_mul, Pr_sum hD, one_mul]


lemma S_congr (D : Matrix I I ℂ) {α β : ℝ → ℝ → ℝ}
    (h : ∀ u ∈ spec D, ∀ v ∈ spec D, α u v = β u v) (B : Matrix I I ℂ) : S D α B = S D β B := by
  unfold S
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by rw [h u hu v hv]

section diag
variable (lam : I → ℝ)

lemma diag_herm : (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

lemma Pr_zero_of {w : ℝ} (i k : I) (hw : lam i ≠ w) :
    Pr (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) w i k = 0 := by
  have := congrFun (congrFun (D_Pr (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) w) i) k
  simp [Matrix.diagonal_mul] at this
  rcases this with h | h
  · exact absurd (by exact_mod_cast h) hw
  · exact h

lemma lam_mem_spec (i : I) : lam i ∈ spec (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) := by
  set D := Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)) with hDdef
  have hD : D.IsHermitian := diag_herm lam
  by_contra hn
  have h1 := congrFun (congrFun (Pr_sum hD) i) i
  rw [Matrix.sum_apply, Matrix.one_apply_eq] at h1
  have : ∑ w ∈ spec D, Pr D w i i = 0 :=
    Finset.sum_eq_zero fun w hw => Pr_zero_of lam i i (fun h => hn (h ▸ hw))
  rw [this] at h1
  exact zero_ne_one h1

lemma Pr_diag {u : ℝ} (hu : u ∈ spec (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)))) (i k : I) :
    Pr (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) u i k = if i = k ∧ lam i = u then 1 else 0 := by
  set D := Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)) with hDdef
  have hD : D.IsHermitian := diag_herm lam
  by_cases h1 : lam i = u
  · by_cases h2 : lam k = u
    · have hs := congrFun (congrFun (Pr_sum hD) i) k
      rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem u hu] at hs
      · rw [hs, Matrix.one_apply]
        by_cases hik : i = k
        · simp [hik, h2]
        · simp [hik]
      · intro w _ hw
        exact Pr_zero_of lam i k (by rw [h1]; exact fun h => hw h.symm)
    · have hh := congrFun (congrFun (Pr_herm D u) i) k
      rw [Matrix.conjTranspose_apply, Pr_zero_of lam k i h2] at hh
      rw [← hh]
      have : ¬ (i = k ∧ lam i = u) := fun ⟨a, _⟩ => h2 (a ▸ h1)
      simp [this]
  · rw [Pr_zero_of lam i k h1]
    simp [h1]


lemma Pr_diag_eq {u : ℝ} (hu : u ∈ spec (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)))) :
    Pr (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) u =
      Matrix.diagonal (fun a => if lam a = u then (1:ℂ) else 0) := by
  ext i k
  rw [Pr_diag lam hu, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

lemma S_diag_apply (α : ℝ → ℝ → ℝ) (B : Matrix I I ℂ) (i j : I) :
    S (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) α B i j = ((α (lam i) (lam j) : ℝ) : ℂ) * B i j := by
  unfold S
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem (lam i) (lam_mem_spec lam i)]
  · rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (lam j) (lam_mem_spec lam j)]
    · rw [Pr_diag_eq lam (lam_mem_spec lam i), Pr_diag_eq lam (lam_mem_spec lam j)]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    · intro v hv hne
      rw [Pr_diag_eq lam (lam_mem_spec lam i), Pr_diag_eq lam hv]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hne]
  · intro u hu hne
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Pr_diag_eq lam hu, Pr_diag_eq lam hv]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hne]

end diag

end PetzAux

theorem solution {I : Type} [Fintype I] [DecidableEq I] :
    (∀ (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      ∀ (lam : I → ℝ), (∀ i, 0 < lam i) → ∀ (B : Matrix I I ℂ) (i j : I),
        JMap f (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) B i j =
          (((lam j * f (lam i / lam j)) : ℝ) : ℂ) * B i j) ∧
    (∀ (f₁ f₂ : ℝ → ℝ), ContinuousOn f₁ (Set.Ioi 0) → ContinuousOn f₂ (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → 0 ≤ f₁ x) → (∀ x : ℝ, 0 < x → 0 ≤ f₂ x) →
      (∀ x : ℝ, 0 < x → f₁ x ≤ f₂ x) →
      ∀ (D : Matrix I I ℂ), D.PosDef → ∀ (B : Matrix I I ℂ),
        0 ≤ (Bᴴ * JMap f₁ D B).trace ∧ (Bᴴ * JMap f₁ D B).trace ≤ (Bᴴ * JMap f₂ D B).trace) := by
  have hJ : ∀ (f : ℝ → ℝ) (D B : Matrix I I ℂ),
      JMap f D B = PetzAux.S D (fun u v => v * f (u / v)) B := by
    intro f D B; unfold JMap PetzAux.S; rfl
  refine ⟨fun f _ _ lam _ B i j => ?_, ?_⟩
  · rw [hJ, PetzAux.S_diag_apply lam]
  · intro f₁ f₂ _ _ h1 h2 h12 D hD B
    have hH := hD.isHermitian
    have pos : ∀ u ∈ spec D, 0 < u := by
      intro u hu
      rw [PetzAux.spec_eq hH] at hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact hD.eigenvalues_pos i
    have tr_eq : ∀ (α : ℝ → ℝ → ℝ),
        (Bᴴ * PetzAux.S D α B).trace =
          ∑ u ∈ spec D, ∑ v ∈ spec D, ((α u v : ℝ) : ℂ) *
            (Bᴴ * (PetzAux.Pr D u * B * PetzAux.Pr D v)).trace := by
      intro α
      unfold PetzAux.S
      simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have t_nonneg : ∀ u v : ℝ, 0 ≤ (Bᴴ * (PetzAux.Pr D u * B * PetzAux.Pr D v)).trace := by
      intro u v
      have e : (Bᴴ * (PetzAux.Pr D u * B * PetzAux.Pr D v)).trace =
          ((PetzAux.Pr D u * B * PetzAux.Pr D v)ᴴ * (PetzAux.Pr D u * B * PetzAux.Pr D v)).trace := by
        simp only [Matrix.conjTranspose_mul, PetzAux.Pr_herm]
        have : (PetzAux.Pr D v * (Bᴴ * (PetzAux.Pr D u * (PetzAux.Pr D u * B))) *
            PetzAux.Pr D v).trace = (Bᴴ * (PetzAux.Pr D u * B * PetzAux.Pr D v)).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [PetzAux.Pr_sq']
          rw [Matrix.trace_mul_comm]
          simp only [mul_assoc]
        rw [← this]
        simp only [mul_assoc, PetzAux.Pr_sq']
      rw [e]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    have coef : ∀ (g : ℝ → ℝ), (∀ x : ℝ, 0 < x → 0 ≤ g x) → ∀ u ∈ spec D, ∀ v ∈ spec D,
        0 ≤ v * g (u / v) := fun g hg u hu v hv =>
      mul_nonneg (pos v hv).le (hg _ (div_pos (pos u hu) (pos v hv)))
    rw [hJ, hJ, tr_eq, tr_eq]
    constructor
    · refine Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => ?_
      exact mul_nonneg (Complex.zero_le_real.mpr (coef f₁ ‹_› u hu v hv)) (t_nonneg u v)
    · refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      refine mul_le_mul_of_nonneg_right ?_ (t_nonneg u v)
      exact Complex.real_le_real.mpr (mul_le_mul_of_nonneg_left
        (h12 _ (div_pos (pos u hu) (pos v hv))) (pos v hv).le)
