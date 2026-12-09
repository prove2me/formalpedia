-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.sum_ite_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:20.442196+00:00
-- url     : https://prove2.me/submissions/39fe0661-021a-4437-8351-d2a0225bf047

import Mathlib
set_option autoImplicit false

theorem solution {α β : Type*} [DecidableEq α] (f : β → α) (T : Finset α) (l : List β) :
    (l.map fun z => if f z ∈ T then (2 : ℝ) else 0).sum =
      2 * ∑ s ∈ T, ((l.filter fun z => f z = s).length : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h : f a ∈ T
    · rw [if_pos h]
      have : ∑ s ∈ T, (((if decide (f a = s) = true then a :: List.filter (fun z => decide (f z = s)) l else List.filter (fun z => decide (f z = s)) l)).length : ℝ)
          = 1 + ∑ s ∈ T, ((l.filter fun z => f z = s).length : ℝ) := by
        rw [← Finset.add_sum_erase T _ h, ← Finset.add_sum_erase T _ h]
        simp only [decide_true, if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [Finset.sum_congr rfl (fun s hs => by rw [if_neg (by simpa [eq_comm] using (Finset.ne_of_mem_erase hs))])]
        ring
      rw [this]; ring
    · rw [if_neg h]
      have : ∑ s ∈ T, (((if decide (f a = s) = true then a :: List.filter (fun z => decide (f z = s)) l else List.filter (fun z => decide (f z = s)) l)).length : ℝ)
          = ∑ s ∈ T, ((l.filter fun z => f z = s).length : ℝ) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [if_neg]
        intro hh; apply h; simp at hh; rw [hh]; exact hs
      rw [this]; ring
