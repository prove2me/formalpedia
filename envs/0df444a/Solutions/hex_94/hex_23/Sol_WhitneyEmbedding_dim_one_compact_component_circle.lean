-- Prove2me | solution 1 for WhitneyEmbedding.dim_one_compact_component_circle
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:33:20.871559+00:00
-- url     : https://prove2.me/submissions/9bbd1263-9ac8-4ac3-9d0e-d8ff31c4f09b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b2.hex_ed.Thm_WhitneyEmbedding_dim_one_component_arc_or_circle
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) (hCk : IsCompact C) :
    ∃ ψ : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧ MapsTo ψ C (Metric.sphere 0 1) ∧
      IsEmbedding (C.restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) ψ y) := by
  rcases WhitneyEmbedding.dim_one_component_arc_or_circle C hC hCc with
    ⟨ψ, hψ, himg, -, -⟩ | ⟨ψ, hψ, himg, hemb, hd⟩
  · -- an arc cannot be compact: its image `(-1, 1)` would be compact
    exfalso
    have hk : IsCompact (Ioo (-1 : ℝ) 1) := by rw [← himg]; exact hCk.image hψ.continuous
    have h1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 1 := hk.isClosed.closure_subset (by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩)
    exact lt_irrefl _ h1.2
  · exact ⟨ψ, hψ, fun y hy => by rw [← himg]; exact mem_image_of_mem ψ hy, hemb, hd⟩
