-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:25.189635+00:00
-- url     : https://prove2.me/submissions/3b216696-0861-410b-a3f3-daa3c890d8a7

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    S.degree hn (ContinuousMap.id (Sphere n)) = 1 :=
  S.orientation.degree_id hn
end SphereOddDegree.SphereDegreeSetup
