-- Prove2me | solution 1 for WhitneyEmbedding.dim_one_component_embedding
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:38:09.729617+00:00
-- url     : https://prove2.me/submissions/26cf7e92-3272-4061-a745-1d67357bdabd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_94.hex_23.Thm_WhitneyEmbedding_dim_one_compact_component_circle
import Theorems.hex_25.hex_cf.Thm_WhitneyEmbedding_dim_one_noncompact_component_interval
open Function Filter Module Set Topology
open scoped Manifold ContDiff

/-- Post-composing with a continuous linear map that has a continuous left inverse keeps
smoothness, the embedding property on `C`, and injectivity of the differential. -/
private lemma comp_linear_embedding {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (C : Set M) (ψ : M → F) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ ψ)
    (hψe : IsEmbedding (C.restrict ψ))
    (hψd : ∀ y ∈ C, Injective (mfderiv (𝓡 n) 𝓘(ℝ, F) ψ y))
    (L : F →L[ℝ] G) (P : G →L[ℝ] F) (hPL : ∀ v, P (L v) = v) :
    ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ (L ∘ ψ) ∧ IsEmbedding (C.restrict (L ∘ ψ)) ∧
      ∀ y ∈ C, Injective (mfderiv (𝓡 n) 𝓘(ℝ, G) (L ∘ ψ) y) := by
  refine ⟨L.contMDiff.comp hψ, ?_, ?_⟩
  · have hL : IsEmbedding L := Function.LeftInverse.isEmbedding hPL P.continuous L.continuous
    exact hL.comp hψe
  · intro y hy
    have hc := mfderiv_comp (I := 𝓡 n) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, G)) y
      (L.mdifferentiableAt) (hψ.mdifferentiableAt (by simp))
    have key : ∀ v, mfderiv (𝓡 n) 𝓘(ℝ, G) (⇑L ∘ ψ) y v =
        L (mfderiv (𝓡 n) 𝓘(ℝ, F) ψ y v) := by
      intro v; rw [hc]; simp [L.mfderiv_eq]; rfl
    intro u v huv
    rw [key, key] at huv
    exact hψd y hy (Function.LeftInverse.injective hPL huv)

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M] (x : M) :
    ∃ C : Set M, IsClopen C ∧ x ∈ C ∧ ∃ φ : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 1) (𝓡 2) ∞ φ ∧ MapsTo φ C (Metric.ball 0 1) ∧
      IsEmbedding (C.restrict φ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) φ y) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M
  refine ⟨connectedComponent x, isClopen_connectedComponent, mem_connectedComponent, ?_⟩
  by_cases hk : IsCompact (connectedComponent x)
  · -- a circle: scale it by `1/2`
    obtain ⟨ψ, hψ, hψC, hψe, hψd⟩ := WhitneyEmbedding.dim_one_compact_component_circle
      (connectedComponent x) isClopen_connectedComponent isConnected_connectedComponent hk
    obtain ⟨hs, he, hd⟩ := comp_linear_embedding _ ψ hψ hψe hψd
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun v => by simp [smul_smul])
    refine ⟨_, hs, fun y hy => ?_, he, hd⟩
    have h1 := hψC hy
    rw [mem_sphere_zero_iff_norm] at h1
    rw [mem_ball_zero_iff]
    simp [norm_smul, h1]; norm_num
  · -- an open interval: put it on the first axis
    obtain ⟨ψ, hψ, hψC, hψe, hψd⟩ := WhitneyEmbedding.dim_one_noncompact_component_interval
      (connectedComponent x) isClopen_connectedComponent isConnected_connectedComponent hk
    obtain ⟨hs, he, hd⟩ := comp_linear_embedding _ ψ hψ hψe hψd
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (fun v => by simp)
    refine ⟨_, hs, fun y hy => ?_, he, hd⟩
    have h1 := hψC hy
    rw [mem_ball_zero_iff]
    simp only [comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs]
    simpa [abs_lt] using h1
