-- Prove2me | solution 1 for GlobalTheory.T.sum_log_div_n_sq_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:09.427387+00:00
-- url     : https://prove2.me/submissions/2dad0f0f-42c2-4e33-9f1f-f63c0f78d1b0

import Mathlib
import Definitions.hex_5f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwo
import Mathlib
import Definitions.hex_34.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwoStatement
import Theorems.hex_45.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Small_log_tail


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) → ∑ n ∈ S, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.log_tail | exact GlobalTheory.CompanionTheory.Ar.Small.log_tail | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.log_tail <;> assumption)
end _root_.GlobalTheory.T
