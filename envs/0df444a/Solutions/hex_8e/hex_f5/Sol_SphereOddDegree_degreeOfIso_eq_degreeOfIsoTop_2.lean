-- Prove2me | solution 2 for SphereOddDegree.degreeOfIso_eq_degreeOfIsoTop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:43.669341+00:00
-- url     : https://prove2.me/submissions/cd4e094a-dec3-40a0-b016-5fdb8675ab6c

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
theorem solution {n : ℕ} (e : SphereTopHomologyIso n)
    (f : C(Sphere n, Sphere n)) :
    degreeOfIso e f = degreeOfIsoTop e (toTopCatSphereSelfMap f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
