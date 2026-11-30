-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_addSlope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:19.852529+00:00
-- url     : https://prove2.me/submissions/e21f39dc-d763-4c3c-9f9d-3289a486cc6e

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_43.hex_64.Thm_GroundTheory_Arith_Abelian_coeff_divDiff
import Theorems.hex_f1.hex_02.Thm_GroundTheory_Arith_Abelian_degree_fin_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : (2 : ℕ∞) ≤ MvPowerSeries.order (addSlope W) := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  have hd2 : d 0 + d 1 < 2 := by rw [degree_fin_two] at hd; exact_mod_cast hd
  rw [addSlope, coeff_divDiff, formalW, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
end GroundTheory.Arith.Abelian
