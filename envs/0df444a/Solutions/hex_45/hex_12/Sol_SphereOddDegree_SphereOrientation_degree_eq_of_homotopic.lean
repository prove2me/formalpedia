-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:45:10.000396+00:00
-- url     : https://prove2.me/submissions/4eb909e1-5fcf-46f9-bec0-9659d274069b

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Theorems.hex_f4.hex_e3.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    o.degree f = o.degree g :=
  degreeOfIso_eq_of_homotopic prism (o.iso n) h
end SphereOddDegree.SphereOrientation
