-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:39.874047+00:00
-- url     : https://prove2.me/submissions/fd5afdce-2d54-4d3a-af1b-18b1ecd925f3

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate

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
theorem _root_.solution (R : W.toAffine.Point) (c : F) : translate W R (ι c) = ι c :=
  (translate W R).commutes c
end GroundTheory.Arith.Abelian
