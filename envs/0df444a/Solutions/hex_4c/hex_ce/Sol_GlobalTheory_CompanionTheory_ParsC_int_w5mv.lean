-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.int_w5mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:05.578627+00:00
-- url     : https://prove2.me/submissions/7b8bfe9d-efce-4ce8-a73c-6a8f0871f8bc

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Theorems.hex_ab.hex_ce.Thm_GlobalTheory_CompanionTheory_ParsC_cov
import Theorems.hex_46.hex_12.Thm_GlobalTheory_CompanionTheory_ParsC_int5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC
namespace GlobalTheory.CompanionTheory.ParsC
theorem _root_.solution (κ : M22) (h : (Matrix.of κ).det ≠ 0) : Integrable (fun z : V2 => w5 (mv κ z)) :=
  (cov ℝ κ h w5).2 int5
end GlobalTheory.CompanionTheory.ParsC
