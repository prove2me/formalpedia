-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_eq_symm_738815862677
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:54.319228+00:00
-- url     : https://prove2.me/submissions/9b2754cd-b72a-46ef-837e-6a10bb4fd6db

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Theorems.hex_db.hex_f0.Thm_SphereOddDegree_singularHomologyMap_eq_of_singularChainHomotopy


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map g = (singularHomologyℤ n).map f :=
  singularHomologyMap_eq_of_singularChainHomotopy H.symm n
end SphereOddDegree
