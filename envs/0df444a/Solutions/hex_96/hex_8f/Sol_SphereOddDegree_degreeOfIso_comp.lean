-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:38.078326+00:00
-- url     : https://prove2.me/submissions/14a779d8-dd42-41dd-b9f2-4ab7f376e80f

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_3e.hex_2b.Thm_SphereOddDegree_inducedOnTopHomology_comp_mul

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    (f g : C(Sphere n, Sphere n)) :
    degreeOfIso e (g.comp f) = degreeOfIso e g * degreeOfIso e f := by
  unfold degreeOfIso
  rw [← RingHom.map_mul, inducedOnTopHomology_comp_mul]
end SphereOddDegree
