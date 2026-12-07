-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwoByTwoMajorant.Gi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:03.15999+00:00
-- url     : https://prove2.me/submissions/9aed64e6-09a9-4ab0-9738-d8e422282a30

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
import Theorems.hex_3b.hex_fe.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_majorant_integrand_nonneg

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
theorem _root_.solution (σ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ Gi σ q := by
  unfold Gi
  split_ifs
  · exact majorant_integrand_nonneg _ _ _ _ _
  · exact le_rfl
end GlobalTheory.CompanionTheory.TwoByTwoMajorant
