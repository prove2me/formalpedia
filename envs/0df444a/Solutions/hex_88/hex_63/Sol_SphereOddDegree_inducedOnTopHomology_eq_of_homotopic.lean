-- Prove2me | solution 1 for SphereOddDegree.inducedOnTopHomology_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:37.450033+00:00
-- url     : https://prove2.me/submissions/a9d3ff48-6b47-4363-a8a0-a45f277978a7

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_02.hex_d6.Thm_SphereOddDegree_toTopCatSphereSelfMap_hom_homotopic
import Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    (prism : SingularPrismOperator) {n : ℕ} {f g : C(Sphere n, Sphere n)}
    (h : ContinuousMap.Homotopic f g) :
    inducedOnTopHomology f = inducedOnTopHomology g :=
  singularHomologyMap_eq_of_homotopic prism (toTopCatSphereSelfMap_hom_homotopic h) n
end SphereOddDegree
