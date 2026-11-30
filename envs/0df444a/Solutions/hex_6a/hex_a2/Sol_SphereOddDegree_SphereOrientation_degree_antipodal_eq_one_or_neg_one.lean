-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_antipodal_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:17:49.079905+00:00
-- url     : https://prove2.me/submissions/8fcd5f26-8810-43e3-bb11-af7853edc5f9

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_18.hex_33.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_one_or_neg_one

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ) :
    o.degree (antipodal n) = 1 ∨ o.degree (antipodal n) = -1 :=
  degreeOfIso_antipodal_eq_one_or_neg_one (o.iso n)
end SphereOddDegree.SphereOrientation
