-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfTheta.im_pos_scaled_upper_half_plane
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:42.024562+00:00
-- url     : https://prove2.me/submissions/40bad4af-dd0e-406f-80d3-c05ab270cd48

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
theorem solution {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * (m : ℂ) ^ 2 * τ).im := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (2 * (m : ℂ) ^ 2 : ℂ) = ((2 * (m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.im_ofReal_mul]
  positivity
