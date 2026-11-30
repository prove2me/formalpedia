-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.not_homotopic_of_degree_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:41:58.732839+00:00
-- url     : https://prove2.me/submissions/f69b4f02-ba0e-4d72-8462-8577ce223874

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_45.hex_12.Thm_SphereOddDegree_SphereOrientation_degree_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : o.degree f ≠ o.degree g) :
    ¬ ContinuousMap.Homotopic f g :=
  fun hh => h (o.degree_eq_of_homotopic prism hh)
end SphereOddDegree.SphereOrientation
