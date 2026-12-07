-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.heightOneOfNonsingular_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:38.717891+00:00
-- url     : https://prove2.me/submissions/b7649236-3761-4e51-9ef4-8416d01d10ff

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
