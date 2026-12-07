-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.Dk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:29.460373+00:00
-- url     : https://prove2.me/submissions/28a68364-a186-4e04-a0da-b5305577147d

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Theorems.hex_f3.hex_bf.Thm_GlobalTheory_CompanionTheory_ParsC_Dk_eq
import Theorems.hex_a7.hex_ee.Thm_GlobalTheory_CompanionTheory_ParsC_determinantWeight_nonneg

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
theorem _root_.solution (N : ℕ) (κ : M22) : 0 ≤ Dk N κ := by
  rw [Dk_eq]; exact div_nonneg (determinantWeight_nonneg κ) (by positivity)
end GlobalTheory.CompanionTheory.ParsC
