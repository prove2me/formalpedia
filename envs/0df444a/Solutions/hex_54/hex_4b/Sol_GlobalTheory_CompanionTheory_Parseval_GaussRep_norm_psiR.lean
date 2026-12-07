-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.GaussRep.norm_psiR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:23.605782+00:00
-- url     : https://prove2.me/submissions/ef39e3d0-3e50-47a3-bbe9-acc92deea540

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau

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
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep
namespace GlobalTheory.CompanionTheory.Parseval.GaussRep
theorem _root_.solution (x : ℝ) : ‖psiR x‖ = 1 := by
  unfold psiR
  have : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.Parseval.GaussRep
