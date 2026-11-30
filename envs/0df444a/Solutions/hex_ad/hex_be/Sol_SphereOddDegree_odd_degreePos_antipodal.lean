-- Prove2me | solution 1 for SphereOddDegree.odd_degreePos_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:31.522853+00:00
-- url     : https://prove2.me/submissions/858f18da-3246-4685-9e4e-93355f05f5e3

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n) :
    Odd (degreePos o hn (antipodal n)) :=
  odd_degreeOfIso_antipodal (o.iso n hn)
end SphereOddDegree
