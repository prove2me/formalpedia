-- Prove2me | solution 3 for SphereOddDegree.sphereOrientationPos_unconditional_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:06.245354+00:00
-- url     : https://prove2.me/submissions/23035c10-2bd9-42b8-99c8-e95eed57627d

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution :
    sphereOrientationPos_unconditional = sphereOrientationPos_from_MV := by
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
  | (try unfold sphereOrientationPos_unconditional; try unfold sphereOrientationPos_from_MV; first | rfl | ring | abel | norm_num | simp_all | grind)
