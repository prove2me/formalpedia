-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:01.80318+00:00
-- url     : https://prove2.me/submissions/34a25c17-23bd-4567-a198-d0949743afe9

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_97.hex_35.Thm_SphereOddDegree_SphereOrientationPos_degree_well_defined
import Theorems.hex_bf.hex_1f.Thm_SphereOddDegree_SphereOrientation_degree_well_defined


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution (S' : SphereDegreeSetup) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) : S.degree hn f = S'.degree hn f :=
  S.orientation.degree_well_defined S'.orientation hn f
end SphereOddDegree.SphereDegreeSetup
