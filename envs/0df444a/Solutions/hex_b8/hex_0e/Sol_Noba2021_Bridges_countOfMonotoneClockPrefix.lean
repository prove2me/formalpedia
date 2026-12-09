-- Prove2me | solution 1 for Noba2021.Bridges.countOfMonotoneClockPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:54:54.400159+00:00
-- url     : https://prove2.me/submissions/c02db343-17c7-4247-870d-900e5c134c11

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (T : ℕ → WithTop ℝ≥0) (hT : Monotone T) (t : ℝ≥0)
    (hf : ∃ n : ℕ, (t:WithTop ℝ≥0)<T n) :
    ∃ k : ℕ, (∀ n<k, T n≤(t:WithTop ℝ≥0)) ∧ (∀ n≥k, (t:WithTop ℝ≥0)<T n) ∧
      (∑' n, if T n≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0)=(k:ℝ≥0∞) := by
  classical
  let k := Nat.find hf
  have h₀ (n : ℕ) (hn : n<k) : T n≤(t:WithTop ℝ≥0) := le_of_not_gt (Nat.find_min hf hn)
  have h₁ (n : ℕ) (hn : k≤n) : (t:WithTop ℝ≥0)<T n := (Nat.find_spec hf).trans_le (hT hn)
  refine ⟨k,h₀,h₁,?_⟩
  have he (n : ℕ) : (if T n≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) =
      if n∈Finset.range k then 1 else 0 := by
    rcases lt_or_ge n k with h|h
    · rw [if_pos (h₀ n h),if_pos (Finset.mem_range.mpr h)]
    · rw [if_neg (h₁ n h).not_ge,if_neg (fun hh => (Finset.mem_range.mp hh).not_ge h)]
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range k) (fun n hn => if_neg hn)]
  calc
    _ = ∑ n ∈ Finset.range k, (1:ℝ≥0∞) := Finset.sum_congr rfl (fun n hn => if_pos hn)
    _ = _ := by simp
