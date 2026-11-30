-- Prove2me | solution 1 for SphereOddDegree.singularBoundary_maps_smallChainSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:44:22.516359+00:00
-- url     : https://prove2.me/submissions/34963cc9-1f69-4d5b-b4bc-2dfd6557483b

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Theorems.hex_ac.hex_f0.Thm_SphereOddDegree_chainGenerator_mem_smallChainSubmodule
import Theorems.hex_af.hex_56.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_chainGenerator_formula
import Theorems.hex_af.hex_1b.Thm_SphereOddDegree_IsSmallSimplex_face


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution
    {𝒰 : OpenCoverData X} (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 (n + 1),
      (singularBoundary R X n).hom c ∈ smallChainSubmodule R X 𝒰 n := by
  intro c hc
  have hle : smallChainSubmodule R X 𝒰 (n + 1)
      ≤ Submodule.comap (singularBoundary R X n).hom (smallChainSubmodule R X 𝒰 n) := by
    rw [smallChainSubmodule, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, singularBoundary_chainGenerator_formula]
    refine Submodule.sum_mem _ ?_
    intro i _
    refine Submodule.smul_mem _ _ ?_
    exact chainGenerator_mem_smallChainSubmodule (hσ.face i)
  exact hle hc
end SphereOddDegree
