-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwoByTwoMajorant.bb_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:11.123392+00:00
-- url     : https://prove2.me/submissions/0e9cf0df-2b24-407a-ac4c-13700b109228

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant
namespace GlobalTheory.CompanionTheory.TwoByTwoMajorant
theorem _root_.solution (p : ℝ) : 0 ≤ bb p := by unfold bb; positivity
end GlobalTheory.CompanionTheory.TwoByTwoMajorant
