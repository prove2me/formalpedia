-- Prove2me | solution 1 for GlobalTheory.T.integral_fundamentalDomain_convolution_comm_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:59.651322+00:00
-- url     : https://prove2.me/submissions/b8a3a0e9-73c5-4da9-baae-3de5335aad25

import Mathlib
import Definitions.hex_33.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuous
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
import Theorems.hex_8e.hex_c5.Thm_GlobalTheory_fubini_right_convolution_bounded_continuous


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
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (μ : Measure G) (𝓕 : Set G), μ 𝓕 < ⊤ → ∀ (m : Measure H) [SFinite m] (α : H → ℂ), Integrable α m → ∀ (ψ φ : G → ℂ), Continuous ψ → Continuous φ → ∀ (A B : ℝ), (∀ g, ‖ψ g‖ ≤ A) → (∀ g, ‖φ g‖ ≤ B) → IntegrableOn (fun x => ψ x * ∫ h, α h * φ (x * (h : G)) ∂m) 𝓕 μ ∧ Integrable (fun h : H => α h * ∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) m ∧ ∫ x in 𝓕, ψ x * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ = ∫ h, α h * (∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) ∂m := by
  first | exact @GlobalTheory.fubini_right_convolution_bounded_continuous | exact GlobalTheory.fubini_right_convolution_bounded_continuous | (intros; apply GlobalTheory.fubini_right_convolution_bounded_continuous <;> assumption)
end _root_.GlobalTheory.T
