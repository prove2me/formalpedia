-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.divisorOf_translate_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:58.598745+00:00
-- url     : https://prove2.me/submissions/57f91ef4-38d1-473c-b4dc-7d6bae8972e3

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_29.hex_7e.Thm_GroundTheory_Arith_Abelian_ordPoint_translate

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
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (R : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0)
    (P : W.toAffine.Point) : divisorOf W (translate W R f) P = divisorOf W f (P + R) := by
  rw [divisorOf_apply, divisorOf_apply, ordPoint_translate W P R hf]
end GroundTheory.Arith.Abelian
