-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.odd_degree_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:16.567522+00:00
-- url     : https://prove2.me/submissions/02107f1f-cd19-476f-9ff9-39515fbead2b

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ) : Odd (o.degree (antipodal n)) :=
  odd_degreeOfIso_antipodal (o.iso n)
end SphereOddDegree.SphereOrientation
