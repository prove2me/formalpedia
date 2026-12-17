-- Prove2me | solution 1 for WhitneyEmbedding.strong_embedding_low_dimensions
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:03:02.784289+00:00
-- url     : https://prove2.me/submissions/7d397c0f-0c13-4e54-b78f-b00db213ebd1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_77.hex_9b.Thm_WhitneyEmbedding_embedding_of_clopen_local_embeddings
import Theorems.hex_a0.hex_63.Thm_WhitneyEmbedding_dim_one_component_embedding
import Theorems.hex_85.hex_ec.Thm_WhitneyEmbedding_dim_two_component_embedding
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 2)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (e : M → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (he : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ e) (hei : IsClosedEmbedding e)
    (hed : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) e x)) :
    ∃ f : M → EuclideanSpace ℝ (Fin (2 * n)),
      ContMDiff (𝓡 n) (𝓡 (2 * n)) ∞ f ∧ IsEmbedding f ∧
      ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n)) f x) := by
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact WhitneyEmbedding.embedding_of_clopen_local_embeddings 1 2 (by norm_num)
      WhitneyEmbedding.dim_one_component_embedding
  · exact WhitneyEmbedding.embedding_of_clopen_local_embeddings 2 4 (by norm_num)
      WhitneyEmbedding.dim_two_component_embedding
