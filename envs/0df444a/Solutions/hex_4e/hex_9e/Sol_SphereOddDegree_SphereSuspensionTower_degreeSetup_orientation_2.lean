-- Prove2me | solution 2 for SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:56.064876+00:00
-- url     : https://prove2.me/submissions/ed3c9ca4-70ba-4f2c-bfd2-c95d65a8835a

import Mathlib
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (T : SphereSuspensionTower)
    (prism : SingularPrismOperator) :
    (T.degreeSetup prism).orientation = T.orientation := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold T.degreeSetup; try unfold prism; try unfold orientation; first | rfl | ring | abel | norm_num | simp_all | grind)
