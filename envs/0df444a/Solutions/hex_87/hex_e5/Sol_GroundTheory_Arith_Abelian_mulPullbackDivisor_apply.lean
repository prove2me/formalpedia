-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mulPullbackDivisor_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:32.274076+00:00
-- url     : https://prove2.me/submissions/d4c997f0-935f-4074-9a26-81dff67c115b

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℤ} (hn : (n : F) ≠ 0) (D : CurveDivisor W)
    (P : W.toAffine.Point) : mulPullbackDivisor W hn D P = D (n • P) := rfl
end GroundTheory.Arith.Abelian
