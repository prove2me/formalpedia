-- Prove2me | solution 1 for ThreePrimes.K3_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.518908+00:00
-- url     : https://prove2.me/submissions/208fc710-1d13-4025-b20b-4845b60cce6e

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (N : ℕ) : ((N / 3 : ℕ) : ℝ) ^ 2 ≤ K3 N := by
  set k := N / 3
  have hk : 3 * k ≤ N := Nat.mul_div_le N 3
  unfold K3
  have hnn : ∀ a ∈ Ioc 0 N, 0 ≤ ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
      if a + b + c = N then (1 : ℝ) else 0 := fun a _ ↦
    sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
  have hsub : Ioc 0 k ⊆ Ioc 0 N := Ioc_subset_Ioc_right (by omega)
  calc ((k : ℕ) : ℝ) ^ 2 = ∑ a ∈ Ioc 0 k, ∑ b ∈ Ioc 0 k, (1 : ℝ) := by
        simp [sq]
    _ ≤ ∑ a ∈ Ioc 0 k, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
          if a + b + c = N then (1 : ℝ) else 0 := by
        refine sum_le_sum fun a ha ↦ ?_
        calc ∑ b ∈ Ioc 0 k, (1 : ℝ)
            = ∑ b ∈ Ioc 0 k, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun b hb ↦ ?_
              have ha' := mem_Ioc.1 ha
              have hb' := mem_Ioc.1 hb
              have hc : N - a - b ∈ Ioc 0 N := mem_Ioc.2 ⟨by omega, by omega⟩
              rw [sum_eq_single_of_mem (N - a - b) hc]
              · rw [if_pos (by omega)]
              · intro c _ hne
                rw [if_neg (by omega)]
          _ ≤ ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0 :=
              sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦
                sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ hnn a ha
