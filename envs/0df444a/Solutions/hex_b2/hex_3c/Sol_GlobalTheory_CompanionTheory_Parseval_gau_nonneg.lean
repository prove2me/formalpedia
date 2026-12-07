-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.gau_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:36:13.3605+00:00
-- url     : https://prove2.me/submissions/dac1f21c-4c6a-4ca8-9335-38285f4e41bd

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable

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
theorem _root_.solution (ε ζ : ℝ) (hε : 0 < ε) : 0 ≤ gau ε ζ :=
  mul_nonneg (inv_nonneg.2 hε.le) (Real.exp_pos _).le
end GlobalTheory.CompanionTheory.Parseval
