-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_maps_smallChainSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:29:17.451996+00:00
-- url     : https://prove2.me/submissions/cfcd1aae-54fa-439c-a395-18bb69a30f03

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Theorems.hex_ed.hex_1b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivision_maps_smallChainSubmodule
import Theorems.hex_18.hex_b9.Thm_P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
import Theorems.hex_93.hex_c7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_zero


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (N n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n := by
  induction N with
  | zero =>
    intro c hc
    rw [barycentricSubdivisionIterLinearMap_zero]
    exact hc
  | succ N ih =>
    intro c hc
    rw [barycentricSubdivisionIterLinearMap_succ']
    exact barycentricSubdivision_maps_smallChainSubmodule R 𝒰 n _ (ih c hc)
end SphereOddDegree.AffineBarycentricSubdivision
