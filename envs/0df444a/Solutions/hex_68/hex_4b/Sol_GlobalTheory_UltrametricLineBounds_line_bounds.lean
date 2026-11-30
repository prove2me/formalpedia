-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.line_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:55:28.299153+00:00
-- url     : https://prove2.me/submissions/619261d9-5205-4818-b155-eb4e8260b41c

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_88.hex_e5.Thm_GlobalTheory_UltrametricLineBounds_add_le
import Theorems.hex_a5.hex_fb.Thm_GlobalTheory_UltrametricLineBounds_sub_le
import Theorems.hex_5d.hex_52.Thm_GlobalTheory_UltrametricLineBounds_norm_one_add
import Theorems.hex_bc.hex_b6.Thm_GlobalTheory_UltrametricLineBounds_mul_le
import Theorems.hex_89.hex_a8.Thm_GlobalTheory_UltrametricLineBounds_one_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {A B z₁ z₂ w₁ w₂ : K} {s : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hs : s < 1)
    (hz₁ : ‖z₁‖ ≤ s) (hz₂ : ‖z₂‖ ≤ s) (hw₁ : ‖w₁‖ ≤ s) (hw₂ : ‖w₂‖ ≤ s) :
    ∃ n : K, 1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂) ≠ 0 ∧
      n * (1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂)) =
        z₁ * z₁ + z₁ * z₂ + z₂ * z₂ + A * (w₂ * w₂) ∧
      ‖n‖ ≤ s * s ∧ ‖w₁ - n * z₁‖ ≤ s := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hz₁
  have hss : s * s < 1 := by nlinarith
  have hD : ‖1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂)‖ = 1 := by
    have h : ‖-(A * (z₁ * (w₁ + w₂)) + B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂))‖ < 1 := by
      rw [norm_neg]
      exact (add_le (one_mul_le hA (mul_le hz₁ (add_le hw₁ hw₂)))
        (one_mul_le hB (add_le (add_le (mul_le hw₁ hw₁) (mul_le hw₁ hw₂))
          (mul_le hw₂ hw₂)))).trans_lt hss
    rw [← norm_one_add h]
    congr 1
    ring
  have hD0 : 1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂) ≠ 0 := by
    intro h
    rw [h] at hD
    simp at hD
  have hN : ‖z₁ * z₁ + z₁ * z₂ + z₂ * z₂ + A * (w₂ * w₂)‖ ≤ s * s :=
    add_le (add_le (add_le (mul_le hz₁ hz₁) (mul_le hz₁ hz₂)) (mul_le hz₂ hz₂))
      (one_mul_le hA (mul_le hw₂ hw₂))
  have hn : ‖(z₁ * z₁ + z₁ * z₂ + z₂ * z₂ + A * (w₂ * w₂)) /
      (1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂))‖ ≤ s * s := by
    rw [norm_div, hD, div_one]
    exact hN
  exact ⟨_, hD0, div_mul_cancel₀ _ hD0, hn, sub_le hw₁ (one_mul_le (hn.trans hss.le) hz₁)⟩
end GlobalTheory.UltrametricLineBounds
