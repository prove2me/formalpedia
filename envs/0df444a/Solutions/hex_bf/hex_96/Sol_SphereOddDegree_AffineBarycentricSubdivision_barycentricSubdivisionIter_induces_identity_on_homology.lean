-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_induces_identity_on_homology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:23.696256+00:00
-- url     : https://prove2.me/submissions/15014ac9-3c4c-498e-9abd-5b8395a4480b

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
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionIterChainMap R X N) n
      = 𝟙 ((singularChainComplex R X).homology n) := by
  rw [(barycentricSubdivisionIter_chainHomotopic_id R X N).homologyMap_eq n,
    HomologicalComplex.homologyMap_id]
end SphereOddDegree.AffineBarycentricSubdivision
