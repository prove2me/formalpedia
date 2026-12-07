-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.lintegral_pi_Kc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:35.290465+00:00
-- url     : https://prove2.me/submissions/5e380faf-1139-42ab-ab3a-e58158aa4bd3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_31.hex_c6.Thm_GlobalTheory_CompanionTheory_RankinKernel_measurable_Kc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution (ρ : Measure F) [SigmaFinite ρ] (σ : ℝ) :
    ∫⁻ p : (Fin 2 → F) × (Fin 2 → F), Kc σ ((p.1 0, p.1 1), (p.2 0, p.2 1))
        ∂(Measure.pi fun _ : Fin 2 => ρ).prod (Measure.pi fun _ : Fin 2 => ρ) =
      ∫⁻ q, Kc σ q ∂(ρ.prod ρ).prod (ρ.prod ρ) := by
  have e := measurePreserving_finTwoArrow ρ
  exact (e.prod e).lintegral_comp (measurable_Kc σ)
end GlobalTheory.CompanionTheory.RankinKernel
