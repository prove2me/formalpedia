-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_Gap4Nef_proof_ae9507d8f918
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:55.596082+00:00
-- url     : https://prove2.me/submissions/eb908be4-10db-44d7-86a2-8a82b364e50b

import Mathlib
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Definitions.hex_c5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace Gap4Nef
theorem _root_.solution : Gap4Nef.Statement := by
  intro d mu τ0 c0 B hc0 hB10 hBc h0 hoth hmu τ
  have hf : (0 : ℝ) ≤ (d.f : ℝ) := Nat.cast_nonneg _
  have hB0 : 0 < B := by linarith
  have hB2 : 0 ≤ B - 2 := by linarith

  have hlhs : 4 * (d.f : ℝ) * ‖mu‖ ≤ 4 * (d.f : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmu (by positivity : (0 : ℝ) ≤ 4 * (d.f : ℝ))
    simpa using this
  by_cases hτ : τ = τ0
  · rw [hτ]

    have hmid : 4 * (d.f : ℝ) ≤ (B - 2) * (5 * (d.f : ℝ) / B) := by
      rw [mul_div_assoc', le_div_iff₀ hB0]
      nlinarith
    calc 4 * (d.f : ℝ) * ‖mu‖ ≤ 4 * (d.f : ℝ) := hlhs
      _ ≤ (B - 2) * (5 * (d.f : ℝ) / B) := hmid
      _ ≤ (B - 2) * gap d τ0 mu := mul_le_mul_of_nonneg_left h0 hB2
  · have hg := hoth τ hτ

    have heq : 8 * (d.f : ℝ) / c0 * (c0 / 2) = 4 * (d.f : ℝ) := by
      field_simp
      ring
    have hmid : 4 * (d.f : ℝ) ≤ (B - 2) * (c0 / 2) := by
      rw [← heq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 4 * (d.f : ℝ) * ‖mu‖ ≤ 4 * (d.f : ℝ) := hlhs
      _ ≤ (B - 2) * (c0 / 2) := hmid
      _ ≤ (B - 2) * gap d τ mu := mul_le_mul_of_nonneg_left hg hB2
end Gap4Nef
end GroundTheory.Heights₂.Heights.TheoremB
