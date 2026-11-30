-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:12:37.741865+00:00
-- url     : https://prove2.me/submissions/7e7d5e65-c02e-4c3e-aaaf-3ac12448fbad

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeOfIso_id



set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ) : o.degree (ContinuousMap.id (Sphere n)) = 1 :=
  degreeOfIso_id (o.iso n)
end SphereOddDegree.SphereOrientation
