-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.wt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:07.311695+00:00
-- url     : https://prove2.me/submissions/8af0f98a-55c7-4661-941d-9df20da27ffa

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_21.hex_60.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_eq_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution (a l : ℝ) (ha : 0 < a) :
    ∫ ζ, wt a l ζ = a * ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹ := by
  have h : wt a l = fun ζ => (fun t : ℝ => (fun s : ℝ => ((1 + |s|) ^ 2)⁻¹) (t / a)) (ζ - l) :=
    funext fun ζ => wt_eq_comp a l ζ ha
  rw [h, integral_sub_right_eq_self (fun t : ℝ => (fun s : ℝ => ((1 + |s|) ^ 2)⁻¹) (t / a)) l,
    Measure.integral_comp_div (fun s : ℝ => ((1 + |s|) ^ 2)⁻¹) a, abs_of_pos ha, smul_eq_mul]
end GlobalTheory.CompanionTheory.Parseval.OneDim
