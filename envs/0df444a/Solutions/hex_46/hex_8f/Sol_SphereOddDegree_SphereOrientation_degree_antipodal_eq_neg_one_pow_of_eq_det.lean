-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_antipodal_eq_neg_one_pow_of_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:43:04.895357+00:00
-- url     : https://prove2.me/submissions/ed68603f-d94e-4c72-a5a6-bd37242e0a67

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_5e.hex_fb.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ)
    (h : DegreeEqAmbientDet (o.iso n)) :
    o.degree (antipodal n) = (-1) ^ (n + 1) :=
  degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det (o.iso n) h
end SphereOddDegree.SphereOrientation
