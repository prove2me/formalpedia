-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisensteinPoissonSummation.norm_ee_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:47.112403+00:00
-- url     : https://prove2.me/submissions/47d0c2d0-42bb-48f8-8696-b6aede0d4ac0

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation
namespace GlobalTheory.CompanionTheory.EisensteinPoissonSummation
theorem _root_.solution (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have : (2 * (Real.pi : ℂ) * I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.EisensteinPoissonSummation
