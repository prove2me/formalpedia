-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:33:21.358854+00:00
-- url     : https://prove2.me/submissions/765b459e-ca42-49df-98da-d51fbb94cd1b

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    (singularHomologyℤ n).map (𝟙 X) = 𝟙 _ :=
  (singularHomologyℤ n).map_id X
end SphereOddDegree
