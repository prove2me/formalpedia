-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.weyl_dual_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:20.635034+00:00
-- url     : https://prove2.me/submissions/1e88c7b3-84b1-4dd0-aede-41120b639ea5

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
open Matrix
namespace QuantumOnePCA369.PauliPCA.WDaux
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
theorem tail_abstract (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (j : Fin m) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = m - (j : ℕ) ∧
      ∀ x ∈ V, RCLike.re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn j * ‖x‖ ^ 2 := by
  refine ⟨Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Ici j : Finset (Fin m)) : Set (Fin m))),
    ?_, fun x hxR => ?_⟩
  · rw [finrank_span_eigenvectorBasis hT hn, Fin.card_Ici]
  rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : j ≤ k
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
  · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
      inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxR (by simpa using hk)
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
theorem tail_matrix (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    ∃ V : Submodule ℂ (n → ℂ), finrank ℂ V = Fintype.card n - (j : ℕ) ∧
      ∀ x ∈ V, (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ j * (star x ⬝ᵥ x).re := by
  set e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  obtain ⟨W, hW, hWx⟩ := tail_abstract (T := Matrix.toEuclideanLin A)
    (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) finrank_euclideanSpace j
  refine ⟨W.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq]; exact hW, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hWx y hy
  show (star (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp y)).re ≤
    hA.eigenvalues₀ j * (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp y).re
  rw [← quad_eq, ← norm_sq_eq]; exact this
theorem weyl_dual (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A + B).IsHermitian) (i j k : ℕ) (hi : i < Fintype.card n) (hj : j < Fintype.card n)
    (hk : k + (Fintype.card n - 1) = i + j) :
    hA.eigenvalues₀ ⟨i, hi⟩ + hB.eigenvalues₀ ⟨j, hj⟩ ≤ hAB.eigenvalues₀ ⟨k, by omega⟩ := by
  obtain ⟨-, ⟨HA, hHAdim, hHA⟩⟩ := hermitian_courant_fischer A hA ⟨i, hi⟩
  obtain ⟨-, ⟨HB, hHBdim, hHB⟩⟩ := hermitian_courant_fischer B hB ⟨j, hj⟩
  obtain ⟨T, hTdim, hT⟩ := tail_matrix (A + B) hAB ⟨k, by omega⟩
  have hle : ∀ W : Submodule ℂ (n → ℂ), finrank ℂ W ≤ Fintype.card n := fun W => by
    have := Submodule.finrank_le W; rwa [Module.finrank_fintype_fun_eq_card] at this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq HA HB
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (HA ⊓ HB) T
  have hne : HA ⊓ HB ⊓ T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h2
    have e1 : finrank ℂ HA = i + 1 := hHAdim
    have e2 : finrank ℂ HB = j + 1 := hHBdim
    have e3 : finrank ℂ T = Fintype.card n - k := hTdim
    have := hle (HA ⊔ HB); have := hle (HA ⊓ HB ⊔ T)
    omega
  obtain ⟨x, ⟨⟨hxA, hxB⟩, hxT⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha := hHA x hxA
  have hb := hHB x hxB
  have ht := hT x hxT
  rw [add_mulVec, dotProduct_add, Complex.add_re] at ht
  have hpos : 0 < (star x ⬝ᵥ x).re := by
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
      simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
    rw [this]
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨l, Finset.mem_univ _, Complex.normSq_pos.2 hl⟩
  nlinarith
end MatrixForm
end QuantumOnePCA369.PauliPCA.WDaux
open Matrix in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian) (i j k : ℕ) (hi : i < Fintype.card n) (hj : j < Fintype.card n) (hk : k + (Fintype.card n - 1) = i + j), hA.eigenvalues₀ ⟨i, hi⟩ + hB.eigenvalues₀ ⟨j, hj⟩ ≤ hAB.eigenvalues₀ ⟨k, by omega⟩ := by
  intro n _ _ A B hA hB hAB i j k hi hj hk
  exact QuantumOnePCA369.PauliPCA.WDaux.weyl_dual A B hA hB hAB i j k hi hj hk
