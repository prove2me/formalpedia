-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_eq_postcomp_a5d14aef8a93
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:53.846422+00:00
-- url     : https://prove2.me/submissions/915ec45f-6119-44df-bad2-c70b919a93af

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Theorems.hex_db.hex_f0.Thm_SphereOddDegree_singularHomologyMap_eq_of_singularChainHomotopy


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (h : Y ⟶ Z) {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map (f ≫ h) = (singularHomologyℤ n).map (g ≫ h) :=
  singularHomologyMap_eq_of_singularChainHomotopy (singularChainHomotopy_postcomp h H) n
end SphereOddDegree
