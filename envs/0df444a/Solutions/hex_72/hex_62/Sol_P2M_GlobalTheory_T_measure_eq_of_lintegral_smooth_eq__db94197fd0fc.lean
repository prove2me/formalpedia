-- Prove2me | solution 1 for P2M_GlobalTheory_T_measure_eq_of_lintegral_smooth_eq__db94197fd0fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:26.93889+00:00
-- url     : https://prove2.me/submissions/5a6d4eb6-ec05-4eeb-a2c1-2995488219e0

import Mathlib
import Definitions.hex_34.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEq
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEqStatement
import Theorems.hex_28.hex_b6.Thm_GlobalTheory_measure_eq_of_lintegral_smooth_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (m₁ m₂ : Measure (Fin N → ℝ)) [IsFiniteMeasureOnCompacts m₂], (∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → ∫⁻ x, ENNReal.ofReal (φ x) ∂m₁ = ∫⁻ x, ENNReal.ofReal (φ x) ∂m₂) → m₁ = m₂ := by
  first | exact @GlobalTheory.measure_eq_of_lintegral_smooth_eq | exact GlobalTheory.measure_eq_of_lintegral_smooth_eq | (intros; apply GlobalTheory.measure_eq_of_lintegral_smooth_eq <;> assumption)
end _root_.GlobalTheory.T
