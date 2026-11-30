-- Prove2me | solution 1 for GlobalTheory.FockSeq.star_wt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:02:04.938579+00:00
-- url     : https://prove2.me/submissions/b7a83140-0e74-4014-b1f8-a395fb7fa3c4

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
namespace GlobalTheory.FockSeq
theorem _root_.solution (α : σ →₀ ℕ) : (starRingEnd ℂ) (wt α) * wt α = (mfact α : ℕ) := by
  have h : Real.sqrt (mfact α : ℝ) * Real.sqrt (mfact α : ℝ) = (mfact α : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  unfold wt
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, h, Complex.ofReal_natCast]
end GlobalTheory.FockSeq
