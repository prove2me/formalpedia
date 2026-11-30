-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_commutes_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:31.357136+00:00
-- url     : https://prove2.me/submissions/35b3445d-6c6d-4656-9dcb-9b82218971a5

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X (n+1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionIterLinearMap R X N (n+1) c)
      = barycentricSubdivisionIterLinearMap R X N n ((singularBoundary R X n).hom c) := by
  have h := (barycentricSubdivisionIterChainMap R X N).comm (n+1) n
  have h3 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  erw [ModuleCat.hom_comp, LinearMap.comp_apply,
       ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  exact h3
end SphereOddDegree.AffineBarycentricSubdivision
