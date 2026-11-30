-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.vinv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:19.976704+00:00
-- url     : https://prove2.me/submissions/43cbc023-3df4-4a37-afaa-046e51e117c3

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : (vv k)⁻¹ = HahnSeries.single (-1) 1 := by
  unfold vv
  exact inv_eq_of_mul_eq_one_right (by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
    HahnSeries.single_zero_one])
end GlobalTheory.PhiGam.Model
