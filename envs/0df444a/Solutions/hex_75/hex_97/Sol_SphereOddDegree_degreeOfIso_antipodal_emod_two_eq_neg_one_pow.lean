-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_emod_two_eq_neg_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:58:55.305993+00:00
-- url     : https://prove2.me/submissions/4dfacde0-71c6-4b40-8bd0-96187c2bea70

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_4a.hex_e8.Thm_SphereOddDegree_neg_one_pow_succ_emod_two
import Theorems.hex_77.hex_e6.Thm_SphereOddDegree_degreeOfIso_antipodal_emod_two

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) % 2 = ((-1 : ℤ) ^ (n + 1)) % 2 := by
  rw [degreeOfIso_antipodal_emod_two, neg_one_pow_succ_emod_two]
end SphereOddDegree
