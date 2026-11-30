-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_kroneckerMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:02:18.971207+00:00
-- url     : https://prove2.me/submissions/4f608183-30f1-4eff-96ea-b1ae4fe23255

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Theorems.hex_3e.hex_0d.Thm_SphereOddDegree_rpAlphaOfFunctional_spec

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (m : MonodromyFunctional n) :
    (kroneckerMap (TopCat.of (RP n)) 1).hom (rpAlpha n m) = m.g :=
  rpAlphaOfFunctional_spec n m.g
end SphereOddDegree
