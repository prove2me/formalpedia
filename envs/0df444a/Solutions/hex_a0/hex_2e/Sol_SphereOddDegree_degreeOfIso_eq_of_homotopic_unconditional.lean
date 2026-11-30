-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_eq_of_homotopic_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:17:50.72928+00:00
-- url     : https://prove2.me/submissions/ef1ac6c3-e41d-4286-89e7-a917f93b07a1

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Theorems.hex_f4.hex_e3.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic
import Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {n : ℕ} (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreeOfIso e f = degreeOfIso e g :=
  degreeOfIso_eq_of_homotopic singularPrismOperator e h
end SphereOddDegree
