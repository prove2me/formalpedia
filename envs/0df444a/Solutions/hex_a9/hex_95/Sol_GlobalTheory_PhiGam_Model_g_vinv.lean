-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.g_vinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:45.575099+00:00
-- url     : https://prove2.me/submissions/ce0a000f-c960-4903-a5ac-5a0d2f16c81a

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne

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
theorem _root_.solution : gE k (vv k)⁻¹ = (vv k)⁻¹ + 1 := by
  have h1 : gE k (vv k) = vv k * ((inv1 k 1 : k⟦X⟧) : k⸨X⸩) := by
    rw [vv_eq, gE_coe, sb_X, map_mul]
  have h2 : ((1 + PowerSeries.X : k⟦X⟧) : k⸨X⸩) * ((inv1 k 1 : k⟦X⟧) : k⸨X⸩) = 1 := by
    rw [← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ k)]
    congr 1
    simpa using powerSeries_oneAddConstMulX_mul_inv k 1
  have h3 : ((1 + PowerSeries.X : k⟦X⟧) : k⸨X⸩) = 1 + vv k := by rw [map_add, map_one, vv_eq]
  rw [h3] at h2
  rw [map_inv₀, h1, mul_inv, ← eq_inv_of_mul_eq_one_left h2, mul_add, mul_one,
    inv_mul_cancel₀ (vv_ne k)]
end GlobalTheory.PhiGam.Model
