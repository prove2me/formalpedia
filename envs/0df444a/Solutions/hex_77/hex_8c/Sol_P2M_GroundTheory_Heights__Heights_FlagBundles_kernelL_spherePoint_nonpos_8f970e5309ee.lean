-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:52.836212+00:00
-- url     : https://prove2.me/submissions/f8c51a76-0bb5-4999-b121-4df6a3d12ebf

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
import Theorems.hex_1f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb
import Theorems.hex_56.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1)
    (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) (φ₁ φ₂ : ℝ) :
    kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ ≤ 0 := by
  obtain ⟨hB, hB₁, hB₂, -⟩ := sqrt_mul_sqrt_le h₁ h₂
  set B := Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2)
  have hc := Real.neg_one_le_cos (φ₂ - φ₁)
  have hc' := Real.cos_le_one (φ₂ - φ₁)
  rw [inner_spherePoint, kernelL]
  have e₁ : 0 ≤ (1 - (c₁ * c₂ + B * Real.cos (φ₂ - φ₁))) / 2 := by nlinarith
  have e₂ : (1 - (c₁ * c₂ + B * Real.cos (φ₂ - φ₁))) / 2 ≤ 1 := by nlinarith
  have := Real.log_nonpos e₁ e₂
  linarith
end GroundTheory.Heights₂.Heights.FlagBundles
