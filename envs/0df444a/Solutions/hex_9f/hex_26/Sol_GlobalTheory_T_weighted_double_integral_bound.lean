-- Prove2me | solution 1 for GlobalTheory.T.weighted_double_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:59.11332+00:00
-- url     : https://prove2.me/submissions/cc804467-5ff2-4208-8437-34f360c8af25

import Mathlib
import Definitions.hex_02.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedDoubleIntegralBound
import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_a3.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedDoubleIntegralBoundStatement
import Theorems.hex_56.hex_5d.Thm_GlobalTheory_CompanionTheory_Shear_integral_shear_le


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
theorem _root_.solution : ∀ (g φ : ℝ → ℝ), Measurable g → Measurable φ → Integrable g → Integrable φ →
    (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) → ∀ α β : ℝ, α ≠ 0 → β ≠ 0 →
    Integrable (fun p : ℝ × ℝ => g (α * p.2 - β * p.1) * (φ p.1 * φ p.2)) ∧
    ∫ p : ℝ × ℝ, g (α * p.2 - β * p.1) * (φ p.1 * φ p.2) ≤ (∫ x, g x) * (∫ x, φ x) / max |α| |β| := by
  first | exact @GlobalTheory.CompanionTheory.Shear.integral_shear_le | exact GlobalTheory.CompanionTheory.Shear.integral_shear_le | (intros; apply GlobalTheory.CompanionTheory.Shear.integral_shear_le <;> assumption)
end _root_.GlobalTheory.T
