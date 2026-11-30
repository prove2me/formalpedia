-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:22:24.315097+00:00
-- url     : https://prove2.me/submissions/7a69ec69-a815-4623-8bce-49b97c097fd6

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction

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
theorem _root_.solution {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1) (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ∧
    Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ≤ 1 - c₁ * c₂ ∧
    Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ≤ 1 + c₁ * c₂ ∧
    (c₁ ≠ c₂ → Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) < 1 - c₁ * c₂) := by
  obtain ⟨a₁, b₁⟩ := h₁
  obtain ⟨a₂, b₂⟩ := h₂
  have hs₁ : Real.sqrt (1 - c₁ ^ 2) ^ 2 = 1 - c₁ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs₂ : Real.sqrt (1 - c₂ ^ 2) ^ 2 = 1 - c₂ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hB2 : (Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2)) ^ 2 = (1 - c₁ ^ 2) * (1 - c₂ ^ 2) := by
    rw [mul_pow, hs₁, hs₂]
  set B := Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2)
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA : 0 ≤ 1 - c₁ * c₂ := by nlinarith
  have hA' : 0 ≤ 1 + c₁ * c₂ := by nlinarith
  refine ⟨hB, ?_, ?_, fun hne => ?_⟩
  · by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg (c₁ - c₂)]
  · by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg (c₁ + c₂)]
  · have hd : 0 < (c₁ - c₂) ^ 2 := by
      have : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      positivity
    by_contra h
    rw [not_lt] at h
    nlinarith
end GroundTheory.Heights₂.Heights.FlagBundles
