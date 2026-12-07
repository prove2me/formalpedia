-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Shear.slice_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:22.202129+00:00
-- url     : https://prove2.me/submissions/5aca75c2-a901-4fb1-9089-c70a3027946d

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_02.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedDoubleIntegralBound
import Theorems.hex_c8.hex_5c.Thm_GroundTheory_LocalField_integral_comp_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shear
namespace GlobalTheory.CompanionTheory.Shear
theorem _root_.solution (g : ℝ → ℝ) {α : ℝ} (c : ℝ) :
    ∫ y : ℝ, g (α * y - c) = |α⁻¹| * ∫ x, g x := by
  have h1 := Measure.integral_comp_mul_left (fun t : ℝ => g (t - c)) α
  have h2 : ∫ t : ℝ, g (t - c) = ∫ x, g x := integral_sub_right_eq_self g c
  rw [h1, h2, smul_eq_mul]
end GlobalTheory.CompanionTheory.Shear
