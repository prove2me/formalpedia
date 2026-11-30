-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_induces_identity_on_homology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:35.821988+00:00
-- url     : https://prove2.me/submissions/e2170e39-15ac-4a9e-a21b-1c8ff3192859

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionChainMap R X) n
      = 𝟙 ((singularChainComplex R X).homology n) := by
  rw [(barycentricSubdivision_chainHomotopic_id R X).homologyMap_eq n,
    HomologicalComplex.homologyMap_id]
end SphereOddDegree.AffineBarycentricSubdivision
