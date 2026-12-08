-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.algebraMap_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:47.196479+00:00
-- url     : https://prove2.me/submissions/149d973f-0b36-4a15-8105-4738db1a0f1b

import Mathlib
import Definitions.hex_9b.hex_ae.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Divisors
import Definitions.hex_c2.hex_94.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
theorem solution (x : F) :
    algebraMap F[X] W.toAffine.CoordinateRing (X - C x) = XClass W.toAffine x := by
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
  | (try unfold algebraMap; try unfold W.toAffine.CoordinateRing; try unfold XClass; first | rfl | ring | abel | norm_num | simp_all | grind)
