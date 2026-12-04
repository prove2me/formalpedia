-- Prove2me | solution 1 for GlobalSinkhorn.eq_25
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:20:33.613483+00:00
-- url     : https://prove2.me/submissions/e9b2ec75-493c-49cc-b590-27df081b1dee

import Mathlib
import Definitions.hex_0e.hex_80.Def_GlobalSinkhorn_s2

/-!
Let `T = toEuclideanLin S`, `A = T†T` (the matrix `SᵀS`), with eigenvalues `μ₀ ≥ μ₁ ≥ …` and
orthonormal eigenvectors `vᵢ`. Then `μᵢ = sᵢ(S)²`, so `0 ≤ μᵢ ≤ s₂² < 1` for `i ≥ 1`.
`A 1 = 1` (doubly stochastic), so `μᵢ ⟨vᵢ,1⟩ = ⟨vᵢ,1⟩`, hence `⟨vᵢ,1⟩ = 0` for `i ≥ 1`;
so `⟨v₀,1⟩ ≠ 0`, and `0 = ⟨1,z⟩ = ∑ ⟨vᵢ,1⟩⟨vᵢ,z⟩ = ⟨v₀,1⟩⟨v₀,z⟩` gives `⟨v₀,z⟩ = 0`.
Parseval: `‖Az‖² = ∑ μᵢ² ⟨vᵢ,z⟩² ≤ s₂⁴ ∑ ⟨vᵢ,z⟩² = s₂⁴ ‖z‖²`.
-/

open Matrix

theorem solution {n : ℕ} (hn : 0 < n) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S ∈ doublyStochastic ℝ (Fin n)) (hs : GlobalSinkhorn.s2 S < 1)
    (z : Fin n → ℝ) (hz : ∑ i, z i = 0) :
    ∑ i, ((Sᵀ * S) *ᵥ z) i ^ 2 ≤ GlobalSinkhorn.s2 S ^ 4 * ∑ i, z i ^ 2 := by
  set T := Matrix.toEuclideanLin S
  have hT := T.isSymmetric_adjoint_comp_self
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set μ := hT.eigenvalues hd
  set v := hT.eigenvectorBasis hd
  have hA : ∀ x : Fin n → ℝ, (LinearMap.adjoint T ∘ₗ T) (WithLp.toLp 2 x) =
      WithLp.toLp 2 ((Sᵀ * S) *ᵥ x) := by
    intro x; rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; ext i
    simp [T, Matrix.mulVec_mulVec]
  have h1 : (Sᵀ * S) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    obtain ⟨-, hr, hc⟩ := mem_doublyStochastic.mp hS
    change (Sᵀ * S) *ᵥ 1 = 1
    rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_transpose, hc]
  have hμ : ∀ i : Fin n, i.val ≠ 0 → 0 ≤ μ i ∧ μ i ≤ GlobalSinkhorn.s2 S ^ 2 := by
    intro i hi
    have e : T.singularValues i ^ 2 = μ i := T.sq_singularValues_fin hd i
    have m := T.singularValues_antitone (show 1 ≤ i.val by omega)
    have p := T.singularValues_nonneg i
    refine ⟨e ▸ sq_nonneg _, ?_⟩
    rw [← e]; unfold GlobalSinkhorn.s2; gcongr
  set A := LinearMap.adjoint T ∘ₗ T
  set Z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  set O : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hAv : ∀ i, A (v i) = μ i • v i := fun i => hT.apply_eigenvectorBasis hd i
  have hAO : A O = O := by rw [hA, h1]
  have hvA : ∀ i x, inner ℝ (v i) (A x) = μ i * inner ℝ (v i) x := by
    intro i x; rw [← hT, hAv, real_inner_smul_left]
  have hdi : ∀ i : Fin n, i.val ≠ 0 → inner ℝ (v i) O = 0 := by
    intro i hi
    have h := hvA i O
    rw [hAO] at h
    have h0 : 0 ≤ GlobalSinkhorn.s2 S := T.singularValues_nonneg 1
    have : μ i < 1 := by nlinarith [hμ i hi]
    have h2 : (1 - μ i) * inner ℝ (v i) O = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by linarith)
  set i0 : Fin n := ⟨0, hn⟩
  have hd0 : inner ℝ (v i0) O ≠ 0 := by
    intro h0
    have hs := v.sum_sq_norm_inner_right O
    rw [Finset.sum_eq_zero (fun i _ => by
      by_cases hi : i.val = 0
      · rw [show i = i0 from Fin.ext hi, h0]; simp
      · rw [hdi i hi]; simp)] at hs
    rw [EuclideanSpace.norm_sq_eq] at hs
    simp [O] at hs
    exact absurd (by exact_mod_cast hs.symm : n = 0) (by omega)
  have hc0 : inner ℝ (v i0) Z = 0 := by
    have hOZ : inner ℝ O Z = 0 := by
      simp [O, Z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hz]
    rw [← v.sum_inner_mul_inner O Z, Finset.sum_eq_single i0 (fun i _ hi => by
      rw [real_inner_comm, hdi i (fun h => hi (Fin.ext h)), zero_mul])
      (by simp)] at hOZ
    rw [real_inner_comm] at hOZ
    exact (mul_eq_zero.mp hOZ).resolve_left hd0
  have hL : ∑ i, ((Sᵀ * S) *ᵥ z) i ^ 2 = ‖A Z‖ ^ 2 := by
    rw [hA, EuclideanSpace.norm_sq_eq]; simp
  have hR : ∑ i, z i ^ 2 = ‖Z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Z]
  rw [hL, hR, ← v.sum_sq_norm_inner_right, ← v.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [hvA, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases hi : i.val = 0
  · rw [show i = i0 from Fin.ext hi, hc0]; simp
  · obtain ⟨a, b⟩ := hμ i hi
    have : μ i ^ 2 ≤ GlobalSinkhorn.s2 S ^ 4 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
