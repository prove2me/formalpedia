-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.tele_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:15.391892+00:00
-- url     : https://prove2.me/submissions/400cc309-9877-47c1-a330-d5ee8f7bc7ea

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_4d.hex_84.Thm_Formalism_MainNotions_TwistedPlaces_Sums_step_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (u M : ℝ) (hu : 1 ≤ u) (hM : 1 ≤ M) (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.log (u + ((j : ℝ) + 1) * M) / (u + ((j : ℝ) + 1) * M) ^ 2 ≤
      (frobeniusStickelbergerDetMulSigmaCube u - frobeniusStickelbergerDetMulSigmaCube (u + (J : ℝ) * M)) / M := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hJ : 1 ≤ u + (J : ℝ) * M := by
      have : (0:ℝ) ≤ (J : ℝ) * M := by positivity
      linarith
    have hs := step_le (u + (J : ℝ) * M) M hJ hM
    have e1 : u + ((J : ℝ) + 1) * M = u + (J : ℝ) * M + M := by ring
    have e2 : u + ((J + 1 : ℕ) : ℝ) * M = u + (J : ℝ) * M + M := by push_cast; ring
    rw [e1, e2]
    have : (frobeniusStickelbergerDetMulSigmaCube u - frobeniusStickelbergerDetMulSigmaCube (u + ↑J * M)) / M + (frobeniusStickelbergerDetMulSigmaCube (u + ↑J * M) - frobeniusStickelbergerDetMulSigmaCube (u + ↑J * M + M)) / M =
        (frobeniusStickelbergerDetMulSigmaCube u - frobeniusStickelbergerDetMulSigmaCube (u + ↑J * M + M)) / M := by ring
    linarith
end Formalism.MainNotions.TwistedPlaces.Sums
