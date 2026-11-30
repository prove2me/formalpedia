-- Prove2me | solution 1 for GlobalTheory.sum_log_div_sq_primes_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:46.234035+00:00
-- url     : https://prove2.me/submissions/3297151b-2623-4b15-83c9-02962557bd81

import Mathlib
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Theorems.hex_9e.hex_08.Thm_GlobalTheory_sum_log_div_sq_primes_gt_le_four_log_four_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (B : ℝ) (n : ℕ), 1 ≤ B →
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
      Real.log p / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / B := by
  intro B n hB
  refine sum_log_div_sq_primes_gt_le_four_log_four_div n B n hB ?_
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith
end GlobalTheory
