-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.gau_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:28.038761+00:00
-- url     : https://prove2.me/submissions/086c3310-445d-4d58-801a-89989b04fc70

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_CompanionTheory_Parseval_gau_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) : Integrable (gau ε) := by
  have : gau ε = fun ζ => ε⁻¹ * Real.exp (-(Real.pi / ε ^ 2) * ζ ^ 2) := funext (gau_eq ε)
  rw [this]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
end GlobalTheory.CompanionTheory.Parseval
