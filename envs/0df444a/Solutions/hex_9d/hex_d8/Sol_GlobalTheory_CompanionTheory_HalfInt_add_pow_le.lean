-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.add_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:43.489101+00:00
-- url     : https://prove2.me/submissions/672faeee-bd34-4500-8711-7bd10b131c84

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
theorem solution {A A' : ℕ} (h : A ≤ A') {y : ℝ} (hy : 0 < y) :
    y ^ A + y⁻¹ ^ A ≤ 2 * (y ^ A' + y⁻¹ ^ A') := by
  by_cases h1 : 1 ≤ y
  · have hA : y ^ A ≤ y ^ A' := pow_le_pow_right₀ h1 h
    have hinv : y⁻¹ ^ A ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hy.le) (inv_le_one_of_one_le₀ h1)
    have h1le : 1 ≤ y ^ A' := one_le_pow₀ h1
    have hpos : 0 ≤ y⁻¹ ^ A' := by positivity
    linarith
  · have hlt : y < 1 := lt_of_not_ge h1
    have hinv1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hlt.le
    have hA : y⁻¹ ^ A ≤ y⁻¹ ^ A' := pow_le_pow_right₀ hinv1 h
    have hyA : y ^ A ≤ 1 := pow_le_one₀ hy.le hlt.le
    have h1le : 1 ≤ y⁻¹ ^ A' := one_le_pow₀ hinv1
    have hpos : 0 ≤ y ^ A' := by positivity
    linarith
