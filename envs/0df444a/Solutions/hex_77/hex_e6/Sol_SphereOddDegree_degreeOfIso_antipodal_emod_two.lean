-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_emod_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:22:26.853689+00:00
-- url     : https://prove2.me/submissions/ff0c5093-834c-4ad3-946f-0aff2df54be4

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) % 2 = 1 :=
  Int.odd_iff.mp (odd_degreeOfIso_antipodal e)
end SphereOddDegree
