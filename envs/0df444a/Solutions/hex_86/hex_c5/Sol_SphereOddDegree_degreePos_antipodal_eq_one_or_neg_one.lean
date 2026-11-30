-- Prove2me | solution 1 for SphereOddDegree.degreePos_antipodal_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:24.066132+00:00
-- url     : https://prove2.me/submissions/30c4aa1c-7811-4767-9d9e-2b787d144e96

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_18.hex_33.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) :
    degreePos o hn (antipodal n) = 1 ∨ degreePos o hn (antipodal n) = -1 :=
  degreeOfIso_antipodal_eq_one_or_neg_one (o.iso n hn)
end SphereOddDegree
