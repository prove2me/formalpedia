-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.norm_three_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:17.083515+00:00
-- url     : https://prove2.me/submissions/5167d7e8-993d-4e9c-b818-c077fa4632e0

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {y₁ y₂ y₃ : ℂ} {t : ℝ} (ht : t ≤ 1 / 2)
    (h₁ : ‖y₁‖ ≤ 2 * t) (h₂ : ‖y₂‖ ≤ 2 * t) (h₃ : ‖y₃‖ ≤ 2 * t) :
    ‖(1 + y₁) * (1 + y₂) * (1 + y₃) - 1‖ ≤ 14 * t := by
  have ht0 : 0 ≤ t := by nlinarith [norm_nonneg y₁]
  have e : (1 + y₁) * (1 + y₂) * (1 + y₃) - 1 =
      y₁ + y₂ + y₃ + y₁ * y₂ + y₁ * y₃ + y₂ * y₃ + y₁ * y₂ * y₃ := by ring
  have m₁₂ : ‖y₁ * y₂‖ ≤ 2 * t := by
    rw [norm_mul]
    nlinarith [norm_nonneg y₁, norm_nonneg y₂]
  have m₁₃ : ‖y₁ * y₃‖ ≤ 2 * t := by
    rw [norm_mul]
    nlinarith [norm_nonneg y₁, norm_nonneg y₃]
  have m₂₃ : ‖y₂ * y₃‖ ≤ 2 * t := by
    rw [norm_mul]
    nlinarith [norm_nonneg y₂, norm_nonneg y₃]
  have m₁₂₃ : ‖y₁ * y₂ * y₃‖ ≤ 2 * t := by
    rw [norm_mul]
    have : ‖y₃‖ ≤ 1 := by linarith
    nlinarith [norm_nonneg (y₁ * y₂), norm_nonneg y₃]
  rw [e]
  calc _ ≤ ‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₁ * y₂‖ + ‖y₁ * y₃‖ + ‖y₂ * y₃‖ + ‖y₁ * y₂ * y₃‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        exact norm_add_le _ _
    _ ≤ 14 * t := by linarith
end GlobalTheory.CompanionTheory.EulerThree
