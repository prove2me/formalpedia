-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeightClosed.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:56.08065+00:00
-- url     : https://prove2.me/submissions/6a5694aa-3567-4171-aa6c-6e2167516e5b

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Theorems.hex_69.hex_2b.Thm_GlobalTheory_CompanionTheory_WeightClosed_finiteRing_sq_sub_mul_sq_eq_of_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
namespace GlobalTheory.CompanionTheory.WeightClosed
theorem _root_.solution : ∀ (k : ℕ), 3 ≤ k → ∀ h : Ad3.LR.M22, 0 < (Matrix.of h).det → Ad3.LR.w0 k h = (((Matrix.of h).det : ℝ) : ℂ) ^ (k - 1) * ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I) ^ (-(2 * (k : ℤ) - 1)) * Complex.exp (2 * Real.pi * Complex.I * (((h 0 1 : ℂ) + (h 1 1 : ℂ) * Complex.I) / ((h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I))) :=
  GlobalTheory.CompanionTheory.WeightClosed.finiteRing_sq_sub_mul_sq_eq_of_card
end GlobalTheory.CompanionTheory.WeightClosed
