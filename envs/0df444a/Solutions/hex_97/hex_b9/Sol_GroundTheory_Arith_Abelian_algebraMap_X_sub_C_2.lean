-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.algebraMap_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:13.150417+00:00
-- url     : https://prove2.me/submissions/5bdb07be-05ba-4766-95af-2161a20f4ef9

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
