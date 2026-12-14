-- Prove2me | solution 1 for UnivESD.Universality.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:34:51.892043+00:00
-- url     : https://prove2.me/submissions/55094a1f-12eb-4fd4-afdd-cfd306db65c4

import Mathlib
import Definitions.hex_38.hex_ee.Def_UnivESD_Universality_Basic
import Definitions.hex_f9.hex_2b.Def_UnivESD_Universality_Model

open MeasureTheory Filter Topology

open UnivESD.Universality

set_option autoImplicit false

namespace P2M_a38b771d

open Module InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma norm_sq_eq_repr {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]

variable [FiniteDimensional 𝕜 E]

lemma inner_T_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (x : E) :
    RCLike.re (inner 𝕜 x (T x)) =
      ∑ i, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map x (T x), PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn, ← smul_eq_mul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_mul]
  norm_cast

lemma rayleigh_lower {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (a : Fin n) (x : E) (hx : ∀ i : Fin n, a < i → (hT.eigenvectorBasis hn).repr x i = 0) :
    hT.eigenvalues hn a * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (T x)) := by
  rw [inner_T_eq hT hn x, norm_sq_eq_repr (hT.eigenvectorBasis hn) x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a < i
  · simp [hx i h]
  · push Not at h
    exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn h) (sq_nonneg _)

lemma rayleigh_upper {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (b : Fin n) (x : E) (hx : ∀ i : Fin n, i < b → (hT.eigenvectorBasis hn).repr x i = 0) :
    RCLike.re (inner 𝕜 x (T x)) ≤ hT.eigenvalues hn b * ‖x‖ ^ 2 := by
  rw [inner_T_eq hT hn x, norm_sq_eq_repr (hT.eigenvectorBasis hn) x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i < b
  · simp [hx i h]
  · push Not at h
    exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn h) (sq_nonneg _)

/-- A Courant–Fischer type comparison: if `⟪x, T x⟫ ≤ ⟪x, T' x⟫` on the kernel of `L`, then
`λ_a(T) ≤ λ_b(T')` as soon as `b + #ι ≤ a`. -/
lemma key {T T' : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) {n : ℕ}
    (hn : finrank 𝕜 E = n) (a b : Fin n) {ι : Type*} [Fintype ι] (L : E →ₗ[𝕜] (ι → 𝕜))
    (hcard : (b : ℕ) + Fintype.card ι ≤ a)
    (hle : ∀ x, L x = 0 → RCLike.re (inner 𝕜 x (T x)) ≤ RCLike.re (inner 𝕜 x (T' x))) :
    hT.eigenvalues hn a ≤ hT'.eigenvalues hn b := by
  classical
  set e := hT.eigenvectorBasis hn
  set e' := hT'.eigenvectorBasis hn
  let Φ : E →ₗ[𝕜] ({i : Fin n // a < i} → 𝕜) × ({i : Fin n // i < b} → 𝕜) × (ι → 𝕜) :=
    LinearMap.prod (LinearMap.pi fun i => innerₛₗ 𝕜 (e i))
      (LinearMap.prod (LinearMap.pi fun i => innerₛₗ 𝕜 (e' i)) L)
  have hdim : finrank 𝕜 (({i : Fin n // a < i} → 𝕜) × ({i : Fin n // i < b} → 𝕜) × (ι → 𝕜))
      < finrank 𝕜 E := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
    omega
  obtain ⟨x, hxker, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  rw [LinearMap.mem_ker] at hxker
  have h1 : ∀ i : Fin n, a < i → e.repr x i = 0 := by
    intro i hi
    have := congrArg (fun p => p.1 ⟨i, hi⟩) hxker
    simpa [Φ, OrthonormalBasis.repr_apply_apply] using this
  have h2 : ∀ i : Fin n, i < b → e'.repr x i = 0 := by
    intro i hi
    have := congrArg (fun p => p.2.1 ⟨i, hi⟩) hxker
    simpa [Φ, OrthonormalBasis.repr_apply_apply] using this
  have h3 : L x = 0 := by
    have := congrArg (fun p => p.2.2) hxker
    simpa [Φ] using this
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have := (rayleigh_lower hT hn a x h1).trans ((hle x h3).trans (rayleigh_upper hT' hn b x h2))
  exact le_of_mul_le_mul_right this hpos

end P2M_a38b771d

open Module InnerProductSpace in
open P2M_a38b771d in
theorem solution (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) (hi : 1 ≤ i)
    (hik : i ≤ n - k) :
    singVal (A.submatrix (Fin.castLE (Nat.sub_le n k)) id) i ≤ singVal A i ∧
      singVal A (i + k) ≤ singVal (A.submatrix (Fin.castLE (Nat.sub_le n k)) id) i := by
  classical
  set A' := A.submatrix (Fin.castLE (Nat.sub_le n k)) id with hA'
  set T := Matrix.toEuclideanLin A with hTdef
  set T' := Matrix.toEuclideanLin A' with hT'def
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hkn : k < n := by omega
  have hT := T.isSymmetric_adjoint_comp_self
  have hT' := T'.isSymmetric_adjoint_comp_self
  have hcoord : ∀ x : EuclideanSpace ℂ (Fin n), ∀ r : Fin (n - k),
      T' x r = T x (Fin.castLE (Nat.sub_le n k) r) := by
    intro x r
    simp [T, T', A', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum : ∀ f : Fin n → ℝ, ∑ r : Fin (n - k), f (Fin.castLE (Nat.sub_le n k) r) =
      ∑ r ∈ Finset.univ.map (Fin.castLEEmb (Nat.sub_le n k)), f r := by
    intro f; rw [Finset.sum_map]; rfl
  have hnorm_le : ∀ x, ‖T' x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord]
    rw [hsum (fun r => ‖T x r‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  have hnorm_eq : ∀ x, (∀ r : Fin n, n - k ≤ (r : ℕ) → T x r = 0) →
      ‖T x‖ ^ 2 ≤ ‖T' x‖ ^ 2 := by
    intro x hx
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord]
    rw [hsum (fun r => ‖T x r‖ ^ 2)]
    apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have : n - k ≤ (r : ℕ) := by
      by_contra hlt
      push Not at hlt
      apply hr
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨r, hlt⟩, rfl⟩
    simp [hx r this]
  have hre : ∀ {m : ℕ} (S : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) x,
      RCLike.re (inner ℂ x ((LinearMap.adjoint S ∘ₗ S) x)) = ‖S x‖ ^ 2 := by
    intro m S x
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have e1 : singVal A i = √(hT.eigenvalues hn ⟨i - 1, by omega⟩) := by
    simp only [singVal]; exact T.singularValues_of_lt hn _
  have e2 : singVal A' i = √(hT'.eigenvalues hn ⟨i - 1, by omega⟩) := by
    simp only [singVal]; exact T'.singularValues_of_lt hn _
  have e3 : singVal A (i + k) = √(hT.eigenvalues hn ⟨i + k - 1, by omega⟩) := by
    simp only [singVal]; exact T.singularValues_of_lt hn _
  have hfirst : hT'.eigenvalues hn ⟨i - 1, by omega⟩ ≤ hT.eigenvalues hn ⟨i - 1, by omega⟩ := by
    refine key hT' hT hn ⟨i - 1, by omega⟩ ⟨i - 1, by omega⟩ (ι := Fin 0) 0 (by simp) ?_
    intro x _
    rw [hre, hre]
    exact hnorm_le x
  have hsecond : hT.eigenvalues hn ⟨i + k - 1, by omega⟩ ≤
      hT'.eigenvalues hn ⟨i - 1, by omega⟩ := by
    let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin k → ℂ) :=
      LinearMap.pi fun r => ((EuclideanSpace.proj (⟨n - k + r, by omega⟩ : Fin n) :
        EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ) ∘ₗ T
    refine key hT hT' hn ⟨i + k - 1, by omega⟩ ⟨i - 1, by omega⟩ L (by simp; omega) ?_
    intro x hx
    rw [hre, hre]
    apply hnorm_eq
    intro r hr
    have := congrFun hx ⟨r - (n - k), by omega⟩
    have hr' : (⟨n - k + (r - (n - k)), by omega⟩ : Fin n) = r := by
      ext; simp only; omega
    simpa [L, hr'] using this
  constructor
  · rw [e1, e2]; exact Real.sqrt_le_sqrt hfirst
  · rw [e3, e2]; exact Real.sqrt_le_sqrt hsecond
