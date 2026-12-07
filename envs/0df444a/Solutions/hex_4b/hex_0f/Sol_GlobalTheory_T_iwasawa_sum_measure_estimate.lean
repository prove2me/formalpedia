-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_sum_measure_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:22.113318+00:00
-- url     : https://prove2.me/submissions/bb92ce73-dfe0-4883-85ef-d21490ef2bff

import Mathlib
import Definitions.hex_a3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaSumMeasureEstimate
import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_0e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaSumMeasureEstimateStatement
import Theorems.hex_cb.hex_d8.Thm_GlobalTheory_CompanionTheory_ShellSum_lintegral_le_of_shells


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (q A τ : ℝ) (L : ℤ) (c T₁ T₂ : ℝ≥0∞) (S : ℤ → ℤ → Set X) (Φ : X → ℝ≥0∞), 1 < q → 0 ≤ A → 0 < τ → (∀ m n, MeasurableSet (S m n)) → (∀ m n, n ≤ L → μ (S m n) ≤ ENNReal.ofReal (q ^ (L - n)) * c) → (∑' m : ℤ, (if m ≤ L then ENNReal.ofReal (q ^ ((m : ℝ) / 4)) else 0)) ≤ T₁ → (∑' n : ℤ, (if τ * q ^ (-n) ≤ q ^ L then ENNReal.ofReal (q ^ (-(n : ℝ) / 4)) else 0)) ≤ T₂ → (∀ y, Φ y ≠ 0 → ∃ m n : ℤ, m ≤ L ∧ n ≤ L ∧ τ * q ^ (-n) ≤ q ^ L ∧ y ∈ S m n ∧ Φ y ≤ ENNReal.ofReal (A * q ^ (((n : ℝ) - m) / 4) * q ^ (((m : ℝ) + n) / 2))) → ∫⁻ y, Φ y ∂μ ≤ ENNReal.ofReal (A * q ^ L) * T₁ * T₂ * c := by
  first | exact @GlobalTheory.CompanionTheory.ShellSum.lintegral_le_of_shells | exact GlobalTheory.CompanionTheory.ShellSum.lintegral_le_of_shells | (intros; apply GlobalTheory.CompanionTheory.ShellSum.lintegral_le_of_shells <;> assumption)
end _root_.GlobalTheory.T
