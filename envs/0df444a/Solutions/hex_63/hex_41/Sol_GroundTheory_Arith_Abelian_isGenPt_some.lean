-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isGenPt_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:14.373203+00:00
-- url     : https://prove2.me/submissions/e696fd15-f2aa-4efb-95e9-921c77f548dd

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (E.baseChange L).toAffine.Nonsingular x y) :
    IsGenPt E (.some x y h) ↔ Transcendental F x := Iff.rfl
end GroundTheory.Arith.Abelian
