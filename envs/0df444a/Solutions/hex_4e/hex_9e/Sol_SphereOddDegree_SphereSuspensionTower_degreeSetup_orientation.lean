-- Prove2me | solution 1 for SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:14:26.700127+00:00
-- url     : https://prove2.me/submissions/1bf1b956-9964-42ed-a63b-f1f8aa61f6b4

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
namespace SphereSuspensionTower
theorem _root_.solution (T : SphereSuspensionTower)
    (prism : SingularPrismOperator) :
    (T.degreeSetup prism).orientation = T.orientation := rfl
end SphereSuspensionTower
end SphereOddDegree
