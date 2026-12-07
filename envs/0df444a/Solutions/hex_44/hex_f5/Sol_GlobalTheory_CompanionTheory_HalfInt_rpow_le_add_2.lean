-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfInt.rpow_le_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:44.950507+00:00
-- url     : https://prove2.me/submissions/5c7b0f93-8606-4e70-bc31-e46ceb28269b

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
theorem solution {e : ℝ} {A : ℕ} (h : |e| ≤ A) {y : ℝ} (hy : 0 < y) :
    y ^ e ≤ y ^ A + y⁻¹ ^ A := by
  have ⟨h1, h2⟩ := abs_le.mp h
  by_cases hy1 : 1 ≤ y
  · have hle : y ^ e ≤ y ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 h2
    rw [Real.rpow_natCast] at hle
    linarith [show (0 : ℝ) ≤ y⁻¹ ^ A by positivity]
  · have hlt : y < 1 := lt_of_not_ge hy1
    have hinv1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hlt.le
    have hle : y⁻¹ ^ (-e) ≤ y⁻¹ ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hinv1 (by linarith)
    rw [Real.rpow_natCast, Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv] at hle
    linarith [show (0 : ℝ) ≤ y ^ A by positivity]
