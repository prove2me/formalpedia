-- Prove2me | solution 1 for GlobalTheory.FibreParts.lintegral_parts_balance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:17.310012+00:00
-- url     : https://prove2.me/submissions/c1066be3-a872-4cbf-bfdd-80a4a335681e

import Mathlib
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativeParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.FibreParts
namespace GlobalTheory.FibreParts
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α) (φ : α → ℝ)
    (hφ : Integrable φ μ) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) + ENNReal.ofReal (-(∫ x, φ x ∂μ)) =
      (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) + ENNReal.ofReal (∫ x, φ x ∂μ) := by
  have hP : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) ≠ ⊤ := hφ.lintegral_lt_top.ne
  have hN : (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) ≠ ⊤ := hφ.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ]
  generalize (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = P at hP ⊢
  generalize (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) = N at hN ⊢
  have hp := ENNReal.toReal_nonneg (a := P)
  have hn := ENNReal.toReal_nonneg (a := N)
  rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_toReal hN]
  simp only [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hn]
  generalize P.toReal = p at hp ⊢
  generalize N.toReal = n at hn ⊢
  rcases le_total p n with h | h
  · rw [ENNReal.ofReal_of_nonpos (show p - n ≤ 0 by linarith),
      ← ENNReal.ofReal_add hp (by linarith), add_zero]
    congr 1
    ring
  · rw [ENNReal.ofReal_of_nonpos (show -(p - n) ≤ 0 by linarith),
      ← ENNReal.ofReal_add hn (by linarith), add_zero]
    congr 1
    ring
end GlobalTheory.FibreParts
