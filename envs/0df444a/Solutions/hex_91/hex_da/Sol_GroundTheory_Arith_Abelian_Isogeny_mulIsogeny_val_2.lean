-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.Isogeny.mulIsogeny_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:45.401056+00:00
-- url     : https://prove2.me/submissions/b0240c88-e6d9-433b-8d30-b4ef4a5e31f2

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
omit [IsAlgClosed F]
theorem solution (n : ℤ) (hn : n ≠ 0) : (mulIsogeny E n hn).1 = n • genericPoint E := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
