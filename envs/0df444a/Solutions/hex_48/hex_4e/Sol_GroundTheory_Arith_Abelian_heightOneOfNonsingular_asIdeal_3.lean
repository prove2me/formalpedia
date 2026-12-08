-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.heightOneOfNonsingular_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:42:08.069721+00:00
-- url     : https://prove2.me/submissions/ae6a9d49-ba42-4711-8f9c-28f545155108

import Mathlib
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
import Definitions.hex_9b.hex_ae.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Divisors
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
variable {W}
theorem solution {x y : F} (h : W.toAffine.Nonsingular x y) :
    (heightOneOfNonsingular h).asIdeal = XYIdeal W.toAffine x (C y) := by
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
  | (try unfold asIdeal; try unfold XYIdeal; try unfold W.toAffine; first | rfl | ring | abel | norm_num | simp_all | grind)
