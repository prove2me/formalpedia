-- Prove2me | solution 1 for GroundTheory.LocalField.herbrandPhi_eq_of_algEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:06:37.768019+00:00
-- url     : https://prove2.me/submissions/542d8170-d906-4d87-804f-6a71593943aa

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Theorems.hex_84.hex_c6.Thm_GroundTheory_LocalField_lowerIndex_autCongr
import Theorems.hex_7e.hex_31.Thm_GroundTheory_LocalField_map_lowerRamificationGroup_autCongr
import Theorems.hex_ef.hex_f3.Thm_GroundTheory_LocalField_herbrandPhi_eq_sum_lowerIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra K L₁] [ValuativeExtension K L₁] [FiniteDimensional K L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra K L₂] [ValuativeExtension K L₂] [FiniteDimensional K L₂]
namespace GroundTheory.LocalField
theorem _root_.solution (e : L₁ ≃ₐ[K] L₂) (u : ℝ) :
    herbrandPhi K L₂ u = herbrandPhi K L₁ u := by
  rcases le_or_gt (-1) u with hu | hu
  · rw [herbrandPhi_eq_sum_lowerIndex hu, herbrandPhi_eq_sum_lowerIndex hu]
    have hcard : Nat.card (lowerRamificationGroup K L₂ 0) = Nat.card (lowerRamificationGroup K L₁ 0) := by
      rw [← map_lowerRamificationGroup_autCongr e 0]
      exact Subgroup.card_map_of_injective e.autCongr.injective
    rw [hcard, ← Fintype.sum_equiv e.autCongr.toEquiv
      (fun σ => enatMin (lowerIndex K L₁ σ) (u + 1))
      (fun τ => enatMin (lowerIndex K L₂ τ) (u + 1))
      (fun σ => by
        show _ = enatMin (lowerIndex K L₂ (e.autCongr σ)) (u + 1)
        rw [lowerIndex_autCongr])]
  · rw [herbrandPhi_of_nonpos (by linarith), herbrandPhi_of_nonpos (by linarith)]
end GroundTheory.LocalField
