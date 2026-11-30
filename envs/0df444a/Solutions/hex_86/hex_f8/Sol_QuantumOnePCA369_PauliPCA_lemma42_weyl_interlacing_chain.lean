-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_weyl_interlacing_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:19.085486+00:00
-- url     : https://prove2.me/submissions/c16dc7fe-0186-458b-af51-2568cb7f6e17

import Mathlib
open scoped ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.KEaux
theorem kth_eigenvalue_le {d : ℕ} (ν : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef)
    (i : Fin (Fintype.card (Fin d))) :
    ((i : ℕ) + 1 : ℝ) * hν.isHermitian.eigenvalues₀ i ≤ ν.trace.re := by
  set hH := hν.isHermitian
  set f := hH.eigenvalues₀
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin d))) (β := Fin d)
    (Fintype.card_fin _)
  have hf : ∀ j, hH.eigenvalues (e j) = f j := by
    intro j; simp [IsHermitian.eigenvalues, f, e]
  have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j) ▸ hν.eigenvalues_nonneg (e j)
  have htr : ν.trace.re = ∑ j, f j := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => hf j
  rw [htr]
  calc ((i : ℕ) + 1 : ℝ) * f i = ∑ _j ∈ Finset.Iic i, f i := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ j ∈ Finset.Iic i, f j :=
        Finset.sum_le_sum fun j hj => hH.eigenvalues₀_antitone (Finset.mem_Iic.1 hj)
    _ ≤ ∑ j, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf0 j
end QuantumOnePCA369.PauliPCA.KEaux
namespace QuantumOnePCA369.PauliPCA.WYaux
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
theorem shifted_weyl (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = m) (u : E) (ε : ℝ)
    (h : ∀ x : E, inner 𝕜 u x = 0 →
      RCLike.re (inner 𝕜 (T x) x) ≤ RCLike.re (inner 𝕜 (S x) x) + ε * ‖x‖ ^ 2)
    (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    hT.eigenvalues hn ⟨j + 1, hj⟩ ≤ hS.eigenvalues hn j + ε := by
  by_contra hlt
  rw [not_le] at hlt
  set j' : Fin m := ⟨j + 1, hj⟩
  set P := Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Iic j' : Finset (Fin m)) : Set (Fin m)))
  set R := Submodule.span 𝕜 (hS.eigenvectorBasis hn '' ((Finset.Ici j : Finset (Fin m)) : Set (Fin m)))
  set Q := LinearMap.ker (innerₛₗ 𝕜 u)
  have hPRQ : (P ⊓ R) ⊓ Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨⟨hxP, hxR⟩, hxQ⟩
    have hxu : inner 𝕜 u x = 0 := by simpa [Q] using hxQ
    have h1 : hT.eigenvalues hn j' * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 (T x) x) := by
      rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k ≤ j'
      · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
      · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
          inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxP (by simpa using hk)
        simp [this]
    have h2 : RCLike.re (inner 𝕜 (S x) x) ≤ hS.eigenvalues hn j * ‖x‖ ^ 2 := by
      rw [re_inner_apply_eq_sum hS hn, ← (hS.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn hk) (by positivity)
      · have : inner 𝕜 (hS.eigenvectorBasis hn k) (x) = 0 :=
          inner_eigenvectorBasis_eq_zero_of_mem_span hS hn hxR (by simpa using hk)
        simp [this]
    have h3 := h x hxu
    have hx2 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp this
  have hdim1 := Submodule.finrank_sup_add_finrank_inf_eq P R
  rw [finrank_span_eigenvectorBasis hT hn, finrank_span_eigenvectorBasis hS hn,
    Fin.card_Iic, Fin.card_Ici] at hdim1
  have hle1 : finrank 𝕜 ↥(P ⊔ R) ≤ m := hn ▸ Submodule.finrank_le _
  have hdim2 := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ R) Q
  rw [hPRQ, finrank_bot, add_zero] at hdim2
  have hle2 : finrank 𝕜 ↥((P ⊓ R) ⊔ Q) ≤ m := hn ▸ Submodule.finrank_le _
  have hrk := LinearMap.finrank_range_add_finrank_ker (innerₛₗ 𝕜 u)
  have hr1 : finrank 𝕜 ↥(LinearMap.range (innerₛₗ 𝕜 u)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (innerₛₗ 𝕜 u))
    rwa [Module.finrank_self] at this
  have hj'v : (j' : ℕ) = j + 1 := rfl
  rw [hn] at hrk
  change finrank 𝕜 ↥(LinearMap.range (innerₛₗ 𝕜 u)) + finrank 𝕜 ↥Q = m at hrk
  omega
end Abstract
section MatrixForm
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}
theorem eigenvalues₀_shifted_le (hA : A.IsHermitian) (hB : B.IsHermitian) (v : n → 𝕜) (ε : ℝ)
    (h : ∀ x : n → 𝕜, star v ⬝ᵥ x = 0 → RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤
      RCLike.re (star x ⬝ᵥ (B *ᵥ x)) + ε * RCLike.re (star x ⬝ᵥ x))
    (j : Fin (Fintype.card n)) (hj : (j : ℕ) + 1 < Fintype.card n) :
    hA.eigenvalues₀ ⟨j + 1, hj⟩ ≤ hB.eigenvalues₀ j + ε := by
  refine shifted_weyl _ _ _ (WithLp.toLp 2 v) ε (fun x hx => ?_) j hj
  have hv : star v ⬝ᵥ WithLp.ofLp x = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hx
    rw [dotProduct_comm]; exact hx
  have hx' := h (WithLp.ofLp x) hv
  have key : ∀ M : Matrix n n 𝕜, RCLike.re (inner 𝕜 (Matrix.toEuclideanLin M x) x) =
      RCLike.re (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)) := by
    intro M
    rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    rfl
  have hn : ‖x‖ ^ 2 = RCLike.re (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x) := by
    rw [@norm_sq_eq_re_inner 𝕜, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hn]
  erw [key A, key B]
  exact hx'
end MatrixForm
theorem eigenvalue_chain {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ : Matrix (Fin d) (Fin d) ℂ)
    (hν : ν.PosSemidef) (_hξ : ξ.IsHermitian) (ε : ℝ)
    (hε : ∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < Fintype.card (Fin d)) :
    hσ.eigenvalues₀ ⟨k, hk⟩ ≤ hν.isHermitian.eigenvalues₀ ⟨k - 1, by omega⟩ + ε ∧
    hσ.eigenvalues₀ ⟨k, hk⟩ ≤ ν.trace.re / k + ε := by
  have hk' : k < d := by simpa using hk
  have h1 : hσ.eigenvalues₀ ⟨k, hk⟩ ≤ hν.isHermitian.eigenvalues₀ ⟨k - 1, by omega⟩ + ε := by
    have := eigenvalues₀_shifted_le hσ hν.isHermitian v ε ?_ ⟨k - 1, by omega⟩ (by simp; omega)
    · have hkk : (⟨(k - 1) + 1, by simp; omega⟩ : Fin (Fintype.card (Fin d))) = ⟨k, hk⟩ := by
        ext; simp; omega
      simpa [hkk] using this
    · intro x hx
      have hrank : (lam • vecMulVec v (star v)) *ᵥ x = 0 := by
        rw [Matrix.smul_mulVec, vecMulVec_mulVec, hx]; simp
      rw [add_mulVec, add_mulVec, hrank, zero_add, dotProduct_add, map_add]
      have := hε x
      simpa using this
  refine ⟨h1, ?_⟩
  have hke := QuantumOnePCA369.PauliPCA.KEaux.kth_eigenvalue_le ν hν ⟨k - 1, by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcast : (((k - 1 : ℕ) : ℝ) + 1) = k := by
    rw [Nat.cast_sub hk1]; simp
  rw [hcast] at hke
  have : hν.isHermitian.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ ν.trace.re / k := by
    rw [le_div_iff₀ hkpos]; linarith
  linarith
end QuantumOnePCA369.PauliPCA.WYaux
open Matrix in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef), ξ.IsHermitian → ∀ (ε : ℝ), (∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re) → ∀ (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < Fintype.card (Fin d)), hσ.eigenvalues₀ ⟨k, hk⟩ ≤ hν.isHermitian.eigenvalues₀ ⟨k - 1, by omega⟩ + ε ∧ hσ.eigenvalues₀ ⟨k, hk⟩ ≤ ν.trace.re / k + ε := by
  intro d lam v ν ξ hν hξ ε hε hσ k hk1 hk
  exact QuantumOnePCA369.PauliPCA.WYaux.eigenvalue_chain lam v ν ξ hν hξ ε hε hσ k hk1 hk
