-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.heavy_targets_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:05:44.408539+00:00
-- url     : https://prove2.me/submissions/d5a78d12-03a7-4c18-b482-1bae52f6882d

import Mathlib
set_option autoImplicit false
theorem solution (A B H : Finset ℤ) (n δ : ℝ) (hn : 1 < n) (hA : (A.card : ℝ) ≤ n)
    (hB : (B.card : ℝ) ≤ n)
    (hH : ∀ s ∈ H, n ^ δ * Real.log n ^ 2 ≤ ((A.filter (fun a => s - a ∈ B)).card : ℝ)) :
    (H.card : ℝ) ≤ n ^ (2 - δ) / Real.log n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hsum : ∑ s ∈ H, (A.filter (fun a => s - a ∈ B)).card ≤ A.card * B.card := by
    have h1 : ∑ s ∈ H, (A.filter (fun a => s - a ∈ B)).card =
        ∑ a ∈ A, (H.filter (fun s => s - a ∈ B)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    calc ∑ a ∈ A, (H.filter (fun s => s - a ∈ B)).card ≤ ∑ _a ∈ A, B.card := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.card_le_card_of_injOn (fun s => s - a)
          · intro s hs
            exact (Finset.mem_filter.mp hs).2
          · intro s _ t _ hst
            simp only at hst
            linarith
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  have hsumR : ∑ s ∈ H, ((A.filter (fun a => s - a ∈ B)).card : ℝ) ≤ n ^ (2 : ℝ) := by
    have : (∑ s ∈ H, ((A.filter (fun a => s - a ∈ B)).card : ℝ)) ≤ (A.card : ℝ) * B.card := by
      exact_mod_cast hsum
    calc _ ≤ (A.card : ℝ) * B.card := this
      _ ≤ n * n := mul_le_mul hA hB (by positivity) (by linarith)
      _ = n ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  have hlow : (H.card : ℝ) * (n ^ δ * Real.log n ^ 2) ≤
      ∑ s ∈ H, ((A.filter (fun a => s - a ∈ B)).card : ℝ) := by
    calc (H.card : ℝ) * (n ^ δ * Real.log n ^ 2) = ∑ _s ∈ H, n ^ δ * Real.log n ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hH
  have hpos : 0 < n ^ δ * Real.log n ^ 2 := by positivity
  have hsub : n ^ (2 - δ) = n ^ (2 : ℝ) / n ^ δ := Real.rpow_sub hn0 _ _
  rw [hsub, div_div, le_div_iff₀ hpos]
  linarith
