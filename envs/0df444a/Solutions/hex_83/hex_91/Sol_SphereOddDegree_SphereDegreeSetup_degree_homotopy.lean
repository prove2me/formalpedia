-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:27.712211+00:00
-- url     : https://prove2.me/submissions/9df61562-98e2-4462-8783-6f5b6bc7e151

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_3a.hex_95.Thm_SphereOddDegree_SphereOrientationPos_degree_eq_of_homotopic
import Theorems.hex_45.hex_12.Thm_SphereOddDegree_SphereOrientation_degree_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    S.degree hn f = S.degree hn g :=
  S.orientation.degree_eq_of_homotopic S.prism hn h
end SphereOddDegree.SphereDegreeSetup
