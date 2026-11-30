-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_generator_mem_smallChains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:35.416872+00:00
-- url     : https://prove2.me/submissions/2ce3cca7-8704-4572-9981-dc86e25514a9

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Theorems.hex_ee.hex_61.Thm_SphereOddDegree_AffineBarycentricSubdivision_support_iteratedSubdivision_generator_subset_affineSummands
import Theorems.hex_49.hex_ad.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_generator_support_small
import Theorems.hex_ac.hex_f0.Thm_SphereOddDegree_chainGenerator_mem_smallChainSubmodule


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (n : ℕ) (σ : singularSimplices X n)
    (𝒰 : OpenCoverData X) :
    ∃ N : ℕ, barycentricSubdivisionIterLinearMap R X N n (chainGenerator R X n σ)
      ∈ smallChainSubmodule R X 𝒰 n := by
  obtain ⟨N, hN⟩ := exists_iteratedSubdivision_generator_support_small n σ 𝒰
  refine ⟨N, ?_⟩
  have h_supp := support_iteratedSubdivision_generator_subset_affineSummands R n N σ
  apply Submodule.span_le.mpr _ h_supp
  rintro c ⟨ρs, rfl⟩
  exact chainGenerator_mem_smallChainSubmodule (hN ρs)
end SphereOddDegree.AffineBarycentricSubdivision
