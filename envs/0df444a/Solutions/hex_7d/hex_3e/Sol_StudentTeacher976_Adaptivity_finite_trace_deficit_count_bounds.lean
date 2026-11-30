-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.finite_trace_deficit_count_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:34:57.412938+00:00
-- url     : https://prove2.me/submissions/7f185f0f-3cce-4d70-8604-26c9a71c5f8e

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators
namespace StudentTeacher976.Adaptivity.TraceDeficitCounting

theorem sandwich {α : Type*} [DecidableEq α] (F : Finset α) (ℓ : α → ℕ) (k : ℕ)
    (hbound : ∀ a ∈ F, ℓ a ≤ k) :
    (F.filter fun a => ℓ a < k).card ≤ ∑ a ∈ F, (k-ℓ a) ∧
    (∑ a ∈ F, (k-ℓ a)) ≤ k*(F.filter fun a => ℓ a < k).card ∧
    (F.filter fun a => ℓ a < k).card+(F.filter fun a => ℓ a = k).card = F.card := by
  let S := F.filter fun a => ℓ a < k
  have hsum : (∑ a ∈ S, (k-ℓ a)) = ∑ a ∈ F, (k-ℓ a) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    have hn : ¬ ℓ a < k := fun h => hnot (Finset.mem_filter.mpr ⟨ha,h⟩)
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn)
  have hlo : S.card ≤ ∑ a ∈ S, (k-ℓ a) := by
    calc
      S.card = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, (k-ℓ a) := Finset.sum_le_sum fun a ha =>
        Nat.succ_le_of_lt (Nat.sub_pos_iff_lt.mpr (Finset.mem_filter.mp ha).2)
  have hup : (∑ a ∈ S, (k-ℓ a)) ≤ k*S.card := by
    calc
      _ ≤ ∑ _a ∈ S, k := Finset.sum_le_sum fun a ha => Nat.sub_le k (ℓ a)
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨?_,?_,?_⟩
  · exact hlo.trans_eq hsum
  · exact hsum.symm.trans_le hup
  · have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := fun a => ℓ a < k)
    have heq : (F.filter fun a => ¬ ℓ a < k) = F.filter fun a => ℓ a = k := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hn⟩
        exact ⟨ha,(hbound a ha).antisymm (Nat.le_of_not_gt hn)⟩
      · rintro ⟨ha,he⟩
        exact ⟨ha,by omega⟩
    rw [heq] at hpart
    exact hpart
end StudentTeacher976.Adaptivity.TraceDeficitCounting
end

section
open StudentTeacher976.Adaptivity
open scoped BigOperators
theorem solution {α : Type*} [DecidableEq α] (F : Finset α) (ℓ : α → ℕ) (k : ℕ)
    (hbound : ∀ a ∈ F, ℓ a ≤ k) :
    (F.filter fun a => ℓ a < k).card ≤ ∑ a ∈ F, (k-ℓ a) ∧
    (∑ a ∈ F, (k-ℓ a)) ≤ k*(F.filter fun a => ℓ a < k).card ∧
    (F.filter fun a => ℓ a < k).card+(F.filter fun a => ℓ a = k).card = F.card := TraceDeficitCounting.sandwich F ℓ k hbound
end
