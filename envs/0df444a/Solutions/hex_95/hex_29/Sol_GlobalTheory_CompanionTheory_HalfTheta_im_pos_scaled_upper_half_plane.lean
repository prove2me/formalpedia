-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfTheta.im_pos_scaled_upper_half_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:12.961653+00:00
-- url     : https://prove2.me/submissions/b8896fb5-7714-45cc-a980-cfbc7226df2e

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7b.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImPosScaledUpperHalfPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfTheta
open Complex
open scoped Real
namespace GlobalTheory.CompanionTheory.HalfTheta
theorem _root_.solution {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * (m : ℂ) ^ 2 * τ).im := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (2 * (m : ℂ) ^ 2 * τ) = (((2 * (m : ℝ) ^ 2 : ℝ)) : ℂ) * τ := by push_cast; ring
  rw [this, Complex.im_ofReal_mul]
  positivity
end GlobalTheory.CompanionTheory.HalfTheta
