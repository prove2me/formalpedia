-- Prove2me | solution 1 for GlobalTheory.sum_log_div_sq_primes_gt_le_four_log_four_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:46:40.391702+00:00
-- url     : https://prove2.me/submissions/ad38e026-139f-40e0-851d-dac5341c3a2a

import Mathlib
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Theorems.hex_3e.hex_4d.Thm_GlobalTheory_sum_log_div_sq_primes_block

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
theorem _root_.solution (k : ℕ) : ∀ (B : ℝ) (n : ℕ), 1 ≤ B → (n : ℝ) ≤ B * 2 ^ k →
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
      Real.log p / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / B := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  induction k with
  | zero =>
    intro B n hB hn
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    · positivity
    · intro p hp h
      have : (p : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      simp only [pow_zero, mul_one] at hn
      linarith [h.2]
  | succ k ih =>
    intro B n hB hn
    have hB0 : 0 < B := by linarith
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ 2 * B),
      Finset.filter_filter, Finset.filter_filter]
    have h1 := sum_log_div_sq_primes_block B n hB
    have h2 := ih (2 * B) n (by linarith) (by rw [pow_succ] at hn; linarith)
    have h3 : (range (n + 1)).filter
        (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ ¬ (p : ℝ) ≤ 2 * B) =
        (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ 2 * B < (p : ℝ)) := by
      refine Finset.filter_congr fun p _ => ?_
      constructor
      · rintro ⟨⟨a, -⟩, c⟩
        exact ⟨a, not_le.1 c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨a, by linarith⟩, not_le.2 c⟩
    rw [h3]
    have h5 : 4 * Real.log 4 / B = 2 * Real.log 4 / B + 4 * Real.log 4 / (2 * B) := by
      field_simp; ring
    rw [h5]
    exact add_le_add h1 h2
end GlobalTheory
