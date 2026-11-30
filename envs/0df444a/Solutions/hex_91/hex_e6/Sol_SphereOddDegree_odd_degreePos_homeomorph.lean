-- Prove2me | solution 1 for SphereOddDegree.odd_degreePos_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:21.231593+00:00
-- url     : https://prove2.me/submissions/df8f4484-8bbc-42e4-b6dc-78db4e84bb37

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_ed.hex_18.Thm_SphereOddDegree_odd_degreeOfIso_homeomorph


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (h : Sphere n ≃ₜ Sphere n) :
    Odd (degreePos o hn (h : C(Sphere n, Sphere n))) :=
  odd_degreeOfIso_homeomorph (o.iso n hn) h
end SphereOddDegree
