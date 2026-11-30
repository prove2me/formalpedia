-- Prove2me | solution 1 for SphereOddDegree.homologyMapInDegree_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:27:20.370305+00:00
-- url     : https://prove2.me/submissions/8c4899ef-0091-497e-8f15-2dda974216da

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (n : ℕ) (x : K.homology n) :
    homologyMapInDegree f n x = (HomologicalComplex.homologyMap f n).hom x :=
  rfl
end SphereOddDegree
