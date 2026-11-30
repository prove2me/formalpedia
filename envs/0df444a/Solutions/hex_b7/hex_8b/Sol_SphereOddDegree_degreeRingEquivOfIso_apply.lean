-- Prove2me | solution 1 for SphereOddDegree.degreeRingEquivOfIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:46.69191+00:00
-- url     : https://prove2.me/submissions/a00196d1-c2b5-4cff-a63b-368d5e2b12d5

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (M : ModuleCat.{0} ℤ)
    (e : M ≅ ModuleCat.of ℤ ℤ) (a : End M) :
    degreeRingEquivOfIso M e a = degreeRingHomOfIso M e a := rfl
end SphereOddDegree
