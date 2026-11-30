-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_antipodal_emod_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:59:11.121621+00:00
-- url     : https://prove2.me/submissions/e4e78aa3-b77b-4447-a244-abe33f025435

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_77.hex_e6.Thm_SphereOddDegree_degreeOfIso_antipodal_emod_two

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ) : o.degree (antipodal n) % 2 = 1 :=
  degreeOfIso_antipodal_emod_two (o.iso n)
end SphereOddDegree.SphereOrientation
