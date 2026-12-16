-- Prove2me | solution 1 for WhitneyEmbedding.exists_proper_self_transverse_immersion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:24:47.789135+00:00
-- url     : https://prove2.me/submissions/79a10d58-906f-42ab-961f-32ad840fe612
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_41.hex_12.Thm_WhitneyEmbedding_exists_properly_projectable_immersion
import Theorems.hex_46.hex_f2.Thm_WhitneyEmbedding_exists_generic_linear_self_transverse_immersion
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ) (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (e : M → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (he : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ e) (hei : IsClosedEmbedding e)
    (hed : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) e x)) :
    ∃ f : M → EuclideanSpace ℝ (Fin (2 * n)),
      ContMDiff (𝓡 n) (𝓡 (2 * n)) ∞ f ∧ IsProperMap f ∧
      (∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n)) f x)) ∧
      (∀ x y, x ≠ y → f x = f y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) f x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) f y) :
              Set (EuclideanSpace ℝ (Fin (2 * n))))) = ⊤) := by
  -- Step 1: lift to a properly projectable injective immersion `G : M → ℝ^N`.
  obtain ⟨N, G, v, hG, hGi, hGd, hv, hprop⟩ :=
    WhitneyEmbedding.exists_properly_projectable_immersion n e he hei hed
  -- Step 2: a generic linear map `L : ℝ^N → ℝ^{2n}` with `L v ≠ 0`.
  obtain ⟨L, hLv, himm, htrans⟩ :=
    WhitneyEmbedding.exists_generic_linear_self_transverse_immersion n hn N G hG hGi hGd v hv
  -- Step 3: `f = L ∘ G` has all required properties.
  refine ⟨L ∘ G, ?_, hprop (2 * n) L hLv, himm, htrans⟩
  exact L.contMDiff.comp hG
