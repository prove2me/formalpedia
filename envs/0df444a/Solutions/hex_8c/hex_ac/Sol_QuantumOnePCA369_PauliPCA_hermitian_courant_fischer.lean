-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.hermitian_courant_fischer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:30.471132+00:00
-- url     : https://prove2.me/submissions/a6259683-e290-4369-b68c-ea76963f775a

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.CFaux
open Module InnerProductSpace
section Abstract
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {m : ℕ}
lemma re_inner_apply_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ k, hT.eigenvalues hn k * ‖inner 𝕜 (hT.eigenvectorBasis hn k) (x)‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  have h : inner 𝕜 (T x) (x) = ∑ k, (hT.eigenvalues hn k : 𝕜) * ((‖inner 𝕜 (b k) (x)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← b.sum_inner_mul_inner (T x) x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT (x) (b k), hT.apply_eigenvectorBasis hn k, inner_smul_right, mul_assoc]
    congr 1
    rw [← inner_conj_symm, RCLike.conj_mul]
    norm_cast
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
lemma inner_eigenvectorBasis_eq_zero_of_mem_span (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m)
    {K : Set (Fin m)} {x : E} (hx : x ∈ Submodule.span 𝕜 (hT.eigenvectorBasis hn '' K))
    {k : Fin m} (hk : k ∉ K) : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 := by
  set b := hT.eigenvectorBasis hn
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    exact b.orthonormal.2 hki
  · simp
  · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
  · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
lemma finrank_span_eigenvectorBasis (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m)
    (K : Finset (Fin m)) :
    finrank 𝕜 (Submodule.span 𝕜 (hT.eigenvectorBasis hn '' (K : Set (Fin m)))) = K.card := by
  set b := hT.eigenvectorBasis hn
  have hli : LinearIndependent 𝕜 (fun i : (K : Set (Fin m)) => b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range (fun i : (K : Set (Fin m)) => b i) = b '' (K : Set (Fin m)) := by
    ext y; simp
  rw [← hr, finrank_span_eq_card hli]
  simp
theorem minmax_abstract (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (j : Fin m) :
    (∀ V : Submodule 𝕜 E, (j : ℕ) + 1 ≤ finrank 𝕜 V →
      ∃ x ∈ V, x ≠ 0 ∧ RCLike.re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn j * ‖x‖ ^ 2) ∧
    (∃ V : Submodule 𝕜 E, finrank 𝕜 V = (j : ℕ) + 1 ∧
      ∀ x ∈ V, hT.eigenvalues hn j * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 (T x) x)) := by
  constructor
  · intro V hV
    set R := Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Ici j : Finset (Fin m)) : Set (Fin m)))
    have hVR : V ⊓ R ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq V R
      rw [hbot, finrank_bot, add_zero, finrank_span_eigenvectorBasis hT hn, Fin.card_Ici] at hdim
      have hle : finrank 𝕜 ↥(V ⊔ R) ≤ m := hn ▸ Submodule.finrank_le _
      have hj := j.isLt
      omega
    obtain ⟨x, ⟨hxV, hxR⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVR
    refine ⟨x, hxV, hx0, ?_⟩
    rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
    · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxR (by simpa using hk)
      simp [this]
  · refine ⟨Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Iic j : Finset (Fin m)) : Set (Fin m))),
      ?_, fun x hxP => ?_⟩
    · rw [finrank_span_eigenvectorBasis hT hn, Fin.card_Iic]
    rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
    · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxP (by simpa using hk)
      simp [this]
end Abstract
section MatrixForm
variable {n : Type} [Fintype n] [DecidableEq n]
lemma quad_eq (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) =
      (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)).re := by
  rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
omit [DecidableEq n] in
lemma norm_sq_eq (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
theorem minmax_matrix (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    (∀ V : Submodule ℂ (n → ℂ), (j : ℕ) + 1 ≤ finrank ℂ V →
      ∃ x ∈ V, x ≠ 0 ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ j * (star x ⬝ᵥ x).re) ∧
    (∃ V : Submodule ℂ (n → ℂ), finrank ℂ V = (j : ℕ) + 1 ∧
      ∀ x ∈ V, hA.eigenvalues₀ j * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re) := by
  set e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  have he : ∀ x, e x = WithLp.ofLp x := fun _ => rfl
  obtain ⟨h1, h2⟩ := minmax_abstract (T := Matrix.toEuclideanLin A)
    (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) finrank_euclideanSpace j
  constructor
  · intro V hV
    obtain ⟨x, hxV, hx0, hx⟩ := h1 (V.map e.symm.toLinearMap) (by rw [LinearEquiv.finrank_map_eq]; exact hV)
    refine ⟨e x, ?_, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hxV; simpa using hy
    · simpa using hx0
    · rw [he, ← quad_eq, ← norm_sq_eq]; exact hx
  · obtain ⟨W, hW, hWx⟩ := h2
    refine ⟨W.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq]; exact hW, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hWx y hy
    show hA.eigenvalues₀ j * (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp y).re ≤
      (star (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp y)).re
    rw [← quad_eq, ← norm_sq_eq]; exact this
end MatrixForm
end QuantumOnePCA369.PauliPCA.CFaux
open Matrix in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : Fin (Fintype.card n)), (∀ V : Submodule ℂ (n → ℂ), (j : ℕ) + 1 ≤ Module.finrank ℂ V → ∃ x ∈ V, x ≠ 0 ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ j * (star x ⬝ᵥ x).re) ∧ (∃ V : Submodule ℂ (n → ℂ), Module.finrank ℂ V = (j : ℕ) + 1 ∧ ∀ x ∈ V, hA.eigenvalues₀ j * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re) := by
  intro n _ _ A hA j
  exact QuantumOnePCA369.PauliPCA.CFaux.minmax_matrix A hA j
