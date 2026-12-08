-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.isGenPt_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:11:42.332835+00:00
-- url     : https://prove2.me/submissions/0bd369b6-d321-46dc-a7ec-1437e0be0308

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsGenPt; try unfold some; try unfold Transcendental; first | tauto | simp_all | grind | aesop)
