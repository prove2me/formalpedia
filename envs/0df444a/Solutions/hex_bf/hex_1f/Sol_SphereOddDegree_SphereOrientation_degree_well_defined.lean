-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:20:30.627314+00:00
-- url     : https://prove2.me/submissions/73489989-efdf-4730-b0e0-a92a4573473f

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Theorems.hex_d5.hex_11.Thm_SphereOddDegree_degreeOfIso_well_defined


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (o' : SphereOrientation) {n : ℕ}
    (f : C(Sphere n, Sphere n)) : o.degree f = o'.degree f :=
  degreeOfIso_well_defined (o.iso n) (o'.iso n) f
end SphereOddDegree.SphereOrientation
