-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfInt.add_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:15.196592+00:00
-- url     : https://prove2.me/submissions/5f0dd59c-27fb-4429-9b16-8e93411a7073

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
import Theorems.hex_44.hex_f5.Thm_GlobalTheory_CompanionTheory_HalfInt_rpow_le_add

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
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution {A A' : ℕ} (h : A ≤ A') {y : ℝ} (hy : 0 < y) :
    y ^ A + y⁻¹ ^ A ≤ 2 * (y ^ A' + y⁻¹ ^ A') := by
  have hc : |(A : ℝ)| ≤ A' := by
    rw [abs_of_nonneg (Nat.cast_nonneg A)]; exact_mod_cast h
  have h1 := rpow_le_add hc hy
  have h2 := rpow_le_add (e := -(A : ℝ)) (by rwa [abs_neg]) hy
  rw [Real.rpow_natCast] at h1
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← inv_pow] at h2
  linarith
end GlobalTheory.CompanionTheory.HalfInt
