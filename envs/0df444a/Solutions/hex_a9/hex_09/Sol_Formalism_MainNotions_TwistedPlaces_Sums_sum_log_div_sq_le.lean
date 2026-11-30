-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:02:17.923286+00:00
-- url     : https://prove2.me/submissions/05737b28-b4c5-4e72-99a3-025894e13dea

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_TwistedPlaces_Sums_ap_sum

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
theorem _root_.solution (T : Finset ℕ) :
    ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l), Real.log l / (l : ℝ) ^ 2 ≤ 2 := by
  have h := ap_sum (T.filter (fun l : ℕ => 2 ≤ l)) 1 1 le_rfl le_rfl (by
    intro l hl
    simp only [Finset.mem_filter] at hl
    exact ⟨l - 1, by omega⟩)
  have : frobeniusStickelbergerDetMulSigmaCube ((1 : ℕ) : ℝ) = 2 := by unfold frobeniusStickelbergerDetMulSigmaCube; simp
  rw [this] at h
  simpa using h
end Formalism.MainNotions.TwistedPlaces.Sums
