-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_genX_sub_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:04.506249+00:00
-- url     : https://prove2.me/submissions/36490768-306c-4daa-88f2-d7408d01685f

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_53.hex_de.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_le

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
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (c : F) :
    valuationInfty W (genX W - ι c) = exp 2 := by
  rw [Valuation.map_sub_eq_of_lt_left _ ?_, valuationInfty_genX]
  rw [valuationInfty_genX]
  exact lt_of_le_of_lt (valuationInfty_const_le W c) (by rw [← exp_zero, exp_lt_exp]; norm_num)
end GroundTheory.Arith.Abelian
