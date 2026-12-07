-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwoByTwoMajorant.measurable_Gi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:48.126483+00:00
-- url     : https://prove2.me/submissions/b71945da-bae0-46f7-8b9a-7670492ac820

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
theorem _root_.solution (σ : ℝ) : Measurable (Gi σ) := by
  unfold Gi
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ measurable_const
  unfold G0 aa bb phi
  fun_prop
end GlobalTheory.CompanionTheory.TwoByTwoMajorant
