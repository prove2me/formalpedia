-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.coe_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:44.33112+00:00
-- url     : https://prove2.me/submissions/dd6057d4-149b-49ea-b171-4e8928cb08bd

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne
import Theorems.hex_77.hex_fa.Thm_GlobalTheory_PhiGam_Model_mem_lat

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
theorem _root_.solution (b : k⟦X⟧) : (b : k⸨X⸩) ∈ lat k (-1) := mem_lat.mpr ⟨PowerSeries.X * b, by
  rw [map_mul, ← vv_eq, zpow_neg_one, mul_comm (vv k), mul_inv_cancel_right₀ (vv_ne k)]⟩
end GlobalTheory.PhiGam.Model
