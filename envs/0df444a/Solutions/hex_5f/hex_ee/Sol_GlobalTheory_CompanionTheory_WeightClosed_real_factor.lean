-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeightClosed.real_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:57.462058+00:00
-- url     : https://prove2.me/submissions/4876d576-7e32-471e-ac6b-66faea67b1d6

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightClosed
namespace GlobalTheory.CompanionTheory.WeightClosed
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (Δ : ℝ) (hΔ : 0 < Δ) :
    (Δ⁻¹) ^ ((2 * (k : ℝ) - 1) / 2) * Δ ^ (-(1 : ℝ) / 2) * Δ ^ (2 * (k : ℤ) - 1) = Δ ^ (k - 1) := by
  have h1 : Δ ^ (2 * (k : ℤ) - 1) = Δ ^ (2 * (k : ℝ) - 1) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  rw [h1, Real.inv_rpow hΔ.le, ← Real.rpow_neg hΔ.le, ← Real.rpow_add hΔ, ← Real.rpow_add hΔ,
    ← Real.rpow_natCast]
  congr 1
  push_cast [Nat.cast_sub hk]
  ring
end GlobalTheory.CompanionTheory.WeightClosed
