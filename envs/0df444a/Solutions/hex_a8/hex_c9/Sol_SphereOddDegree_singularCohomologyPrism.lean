-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyPrism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:54.944598+00:00
-- url     : https://prove2.me/submissions/d2a685c3-a0e0-4fed-943a-81f942f87e2f

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R] (M : ModuleCat.{0} R) :
    SingularCohomologyPrism R M :=
  fun H => ⟨singularChainHomotopyOfHomotopyModule R M H⟩
end SphereOddDegree
