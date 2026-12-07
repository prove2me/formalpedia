-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.isGenPt_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:26.308554+00:00
-- url     : https://prove2.me/submissions/b530d5b6-6dc1-46d8-b410-5ab0feb13766

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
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
variable (E : WeierstrassCurve F)
theorem solution {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (E.baseChange L).toAffine.Nonsingular x y) :
    IsGenPt E (.some x y h) ↔ Transcendental F x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
