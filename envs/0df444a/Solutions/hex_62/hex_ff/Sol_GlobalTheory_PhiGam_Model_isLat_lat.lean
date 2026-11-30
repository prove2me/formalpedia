-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.isLat_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:17:19.355437+00:00
-- url     : https://prove2.me/submissions/48bcd5c3-1a7b-4cc1-97b2-4c8cb6fc0e93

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
theorem _root_.solution (a : ℤ) : IsLat (lat k a) := by
  unfold IsLat
  refine ⟨Submodule.fg_span_singleton _, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hmem : vv k ^ a ∈ Submodule.span k⸨X⸩ ((lat k a : Submodule k⟦X⟧ k⸨X⸩) : Set k⸨X⸩) :=
    Submodule.subset_span (by unfold lat; exact Submodule.mem_span_singleton_self _)
  have hy : y = (y * (vv k ^ a)⁻¹) • vv k ^ a := by
    rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (vv_ne k)), mul_one]
  rw [hy]
  exact Submodule.smul_mem _ _ hmem
end GlobalTheory.PhiGam.Model
