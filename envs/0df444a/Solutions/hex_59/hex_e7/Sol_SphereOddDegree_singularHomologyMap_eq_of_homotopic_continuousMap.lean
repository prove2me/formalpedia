-- Prove2me | solution 1 for SphereOddDegree.singularHomologyMap_eq_of_homotopic_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:51:32.084587+00:00
-- url     : https://prove2.me/submissions/10a0e449-a58d-442f-94e8-db3b0fe18fcb

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f)
      = (singularHomologyℤ n).map (TopCat.ofHom g) :=
  singularHomologyMap_eq_of_homotopic prism h n
end SphereOddDegree
