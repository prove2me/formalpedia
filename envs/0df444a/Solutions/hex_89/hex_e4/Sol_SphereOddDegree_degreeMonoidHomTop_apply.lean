-- Prove2me | solution 1 for SphereOddDegree.degreeMonoidHomTop_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:42:02.033063+00:00
-- url     : https://prove2.me/submissions/92cf0b56-6ec7-4c8d-a555-80f0a81b2841

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeMonoidHomTop e g = degreeOfIsoTop e g := rfl
end SphereOddDegree
