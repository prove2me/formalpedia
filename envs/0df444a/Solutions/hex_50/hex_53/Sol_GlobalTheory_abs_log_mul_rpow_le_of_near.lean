-- Prove2me | solution 1 for GlobalTheory.abs_log_mul_rpow_le_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:41.113268+00:00
-- url     : https://prove2.me/submissions/9e7a38b9-70db-4a81-997c-2c9afd464c44

import Mathlib
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParameterIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {x t σ δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (ht : |t - σ| < δ) :
    |Real.log x| * x ^ t ≤ (x ^ (σ - 2 * δ) + x ^ (σ + 2 * δ)) / δ := by
  have ht' := abs_lt.1 ht
  have h1 : 0 ≤ x ^ (σ - 2 * δ) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (σ + 2 * δ) := Real.rpow_nonneg hx.le _
  have hxt : 0 ≤ x ^ t := Real.rpow_nonneg hx.le _
  rcases le_total 1 x with h | h
  · have hl : |Real.log x| ≤ x ^ δ / δ := by
      rw [abs_of_nonneg (Real.log_nonneg h)]; exact Real.log_le_rpow_div hx.le hδ
    have he : x ^ δ * x ^ t ≤ x ^ (σ + 2 * δ) := by
      rw [← Real.rpow_add hx]; exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
    calc |Real.log x| * x ^ t ≤ x ^ δ / δ * x ^ t := mul_le_mul_of_nonneg_right hl hxt
      _ = (x ^ δ * x ^ t) / δ := by ring
      _ ≤ (x ^ (σ - 2 * δ) + x ^ (σ + 2 * δ)) / δ := by gcongr; linarith
  · have hl : |Real.log x| ≤ x ^ (-δ) / δ := by
      rw [abs_of_nonpos (Real.log_nonpos hx.le h), ← Real.log_inv]
      have := Real.log_le_rpow_div (inv_nonneg.2 hx.le) hδ
      rwa [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at this
    have he : x ^ (-δ) * x ^ t ≤ x ^ (σ - 2 * δ) := by
      rw [← Real.rpow_add hx]; exact Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)
    calc |Real.log x| * x ^ t ≤ x ^ (-δ) / δ * x ^ t := mul_le_mul_of_nonneg_right hl hxt
      _ = (x ^ (-δ) * x ^ t) / δ := by ring
      _ ≤ (x ^ (σ - 2 * δ) + x ^ (σ + 2 * δ)) / δ := by gcongr; linarith
end GlobalTheory
