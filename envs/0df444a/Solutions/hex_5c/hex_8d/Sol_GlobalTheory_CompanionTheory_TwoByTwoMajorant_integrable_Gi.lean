-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwoByTwoMajorant.integrable_Gi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:47.43568+00:00
-- url     : https://prove2.me/submissions/0758690f-183e-4db2-9efa-0ef718ffd5a7

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
import Theorems.hex_50.hex_b6.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_Gi_nonneg
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_measurable_Gi
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_lintegral_Gi_lt_top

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
theorem _root_.solution {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : Integrable (Gi σ) :=
  ⟨(measurable_Gi σ).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => Gi_nonneg σ q)).2
      (lintegral_Gi_lt_top h0 h1)⟩
end GlobalTheory.CompanionTheory.TwoByTwoMajorant
