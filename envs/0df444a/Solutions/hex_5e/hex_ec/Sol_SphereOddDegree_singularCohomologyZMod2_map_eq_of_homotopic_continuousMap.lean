-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:03.455796+00:00
-- url     : https://prove2.me/submissions/825abaef-5138-4d9c-9b35-496cd5e13efc

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Theorems.hex_6b.hex_e4.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopic_continuousMap

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) :
    (singularCohomologyZMod2 n).map (TopCat.ofHom f).op
      = (singularCohomologyZMod2 n).map (TopCat.ofHom g).op :=
  singularCohomologyMap_eq_of_homotopic_continuousMap (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) n h
end SphereOddDegree
