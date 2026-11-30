-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:48.740288+00:00
-- url     : https://prove2.me/submissions/104a5417-3cc6-4da5-9f72-d98b20736bb9

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_10.hex_98.Thm_GlobalTheory_PhiGam_Model_nab_coe
import Theorems.hex_e8.hex_91.Thm_GlobalTheory_PhiGam_Model_nab_vinv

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
theorem _root_.solution (x c : k) (b : k⟦X⟧) : ∃ b' : k⟦X⟧,
    (nab (lin (gA k)) - algebraMap k (Module.End k k⸨X⸩) x) (c • (vv k)⁻¹ + b)
      = ((1 - x) * c) • (vv k)⁻¹ + b' := by
  obtain ⟨b₁, hb₁⟩ := nab_coe (k := k) b
  refine ⟨b₁ - PowerSeries.C x * b, ?_⟩
  rw [LinearMap.sub_apply, Module.algebraMap_end_apply, map_add, map_smul, nab_vinv, hb₁]
  simp only [smul_eq k, algebraMap_eq, map_sub, map_mul, map_one, HahnSeries.ofPowerSeries_C]
  ring
end GlobalTheory.PhiGam.Model
