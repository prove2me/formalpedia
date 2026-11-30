-- Prove2me | solution 1 for SphereOddDegree.degreePos_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:10:23.743362+00:00
-- url     : https://prove2.me/submissions/dc4ca4e3-ff7d-4ded-975d-162567d8031a

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f g : C(Sphere n, Sphere n)) :
    degreePos o hn (g.comp f) = degreePos o hn g * degreePos o hn f :=
  degreeOfIso_comp (o.iso n hn) f g
end SphereOddDegree
