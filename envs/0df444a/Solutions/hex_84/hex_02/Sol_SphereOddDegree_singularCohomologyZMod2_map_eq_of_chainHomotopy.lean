-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyZMod2_map_eq_of_chainHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:55.355818+00:00
-- url     : https://prove2.me/submissions/f5ff8f9d-683a-40a1-bc0f-32565e7c75fa

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Theorems.hex_12.hex_23.Thm_SphereOddDegree_singularCohomologyMap_eq_of_chainHomotopy

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy
          (((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).map f)
          (((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).map g)) :
    (singularCohomologyZMod2 n).map f.op = (singularCohomologyZMod2 n).map g.op :=
  singularCohomologyMap_eq_of_chainHomotopy (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n H
end SphereOddDegree
