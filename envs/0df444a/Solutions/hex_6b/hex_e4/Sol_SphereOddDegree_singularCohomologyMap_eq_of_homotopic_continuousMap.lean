-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyMap_eq_of_homotopic_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:06.304653+00:00
-- url     : https://prove2.me/submissions/0d7d1f00-9703-407b-a040-b0136c0c914b

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Theorems.hex_83.hex_24.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopic

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) :
    (singularCohomologyFunctor R M n).map (TopCat.ofHom f).op
      = (singularCohomologyFunctor R M n).map (TopCat.ofHom g).op :=
  singularCohomologyMap_eq_of_homotopic R M n h
end SphereOddDegree
