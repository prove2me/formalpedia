-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_eq_degreeOfIsoTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:02.005128+00:00
-- url     : https://prove2.me/submissions/204de703-b5d7-4355-9748-1d8a215e6dae

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (f : C(Sphere n, Sphere n)) :
    degreeOfIso e f = degreeOfIsoTop e (toTopCatSphereSelfMap f) := rfl
end SphereOddDegree
