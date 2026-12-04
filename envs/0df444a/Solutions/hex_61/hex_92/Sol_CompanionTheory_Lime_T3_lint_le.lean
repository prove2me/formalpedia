-- Prove2me | solution 1 for CompanionTheory.Lime.T3.lint_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:50.756833+00:00
-- url     : https://prove2.me/submissions/d22a96e1-1d33-429e-ab78-068a6cc9b84a

import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Theorems.hex_fa.hex_65.Thm_CompanionTheory_Lime_T3_int_ratio
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {η : Fin m → Bool} (μ : Measure (UJ η)) [μ.IsHaarMeasure] {f : UJ η → ℂ} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : ∀ g, ‖f g‖ ≤ C * (nG g)⁻¹ ^ (2 * m ^ 2 + 1)) :
    ∫⁻ g, ‖f g‖ₑ ∂μ ≤ ENNReal.ofReal (C * (2 * (16 * (m : ℝ) ^ 2 / δ) ^ (2 * m ^ 2))) * μ (nearSet η δ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : Real.sqrt m ≤ m := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  calc ∫⁻ g, ‖f g‖ₑ ∂μ ≤ ∫⁻ g, ENNReal.ofReal C * ENNReal.ofReal ((Real.sqrt (hsG g))⁻¹ ^ (2 * m ^ 2 + 1)) ∂μ := by
        refine lintegral_mono fun g => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hd g)
    _ = ENNReal.ofReal C * ∫⁻ g, ENNReal.ofReal ((Real.sqrt (hsG g))⁻¹ ^ (2 * m ^ 2 + 1)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (2 * (16 * (m : ℝ) ^ 2 / δ) ^ (2 * m ^ 2)) * μ (nearSet η δ)) := by
        refine mul_le_mul_right ((int_ratio hm η μ hδ (by linarith) le_rfl).trans (mul_le_mul_left ?_ _)) _
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) zero_le_two)
        exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
end CompanionTheory.Lime.T3
