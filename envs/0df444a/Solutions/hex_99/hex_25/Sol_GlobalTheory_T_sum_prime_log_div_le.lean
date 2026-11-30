-- Prove2me | solution 1 for GlobalTheory.T.sum_prime_log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:29.443137+00:00
-- url     : https://prove2.me/submissions/29a8648c-088c-4a09-aa21-3564236b5c9c

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLe
import Mathlib
import Definitions.hex_19.hex_26.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLeStatement
import Theorems.hex_9f.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Small_mertens_first_log_four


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
theorem _root_.solution : ∀ x : ℝ, 1 ≤ x → ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + Real.log 4 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.mertens_first_log_four | exact GlobalTheory.CompanionTheory.Ar.Small.mertens_first_log_four | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.mertens_first_log_four <;> assumption)
end _root_.GlobalTheory.T
