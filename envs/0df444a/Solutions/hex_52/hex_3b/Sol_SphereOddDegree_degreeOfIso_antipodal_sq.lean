-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:01:02.969171+00:00
-- url     : https://prove2.me/submissions/490f5f49-eb9d-460c-a730-5bb21d018908

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.degreeOfIso_id



set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) * degreeOfIso e (antipodal n) = 1 := by
  rw [← degreeOfIso_comp, antipodal_comp_antipodal]
  exact degreeOfIso_id e
end SphereOddDegree
