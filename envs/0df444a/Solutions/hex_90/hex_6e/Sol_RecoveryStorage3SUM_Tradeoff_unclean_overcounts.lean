-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.unclean_overcounts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:56.446871+00:00
-- url     : https://prove2.me/submissions/200b3e6f-d907-4e24-ae30-534880716854

import Mathlib
set_option autoImplicit false
theorem solution (cls Q : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ) (x : ℤ × ℤ)
    (hxQ : x ∈ Q) (hxm : x.1 + x.2 ∈ marked) (hxc : x.1 + x.2 ≠ c) :
    ((Q.filter (fun x => x.1 + x.2 = c)).card : ℤ) <
      (Q.card : ℤ) - (((cls.filter (fun x => x.1 + x.2 ∉ marked)) ∩ Q).filter
        (fun x => x.1 + x.2 ≠ c)).card := by
  set out := cls.filter (fun x => x.1 + x.2 ∉ marked)
  have hxo : x ∉ out := by
    intro h
    rw [Finset.mem_filter] at h
    exact h.2 hxm
  have hsub : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) ⊂ Q.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, Finset.mem_filter.mpr ⟨hxQ, hxc⟩, ?_⟩
      intro h
      rw [Finset.mem_filter, Finset.mem_inter] at h
      exact hxo h.1.1
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_inter] at hy
      exact Finset.mem_filter.mpr ⟨hy.1.2, hy.2⟩
  have hlt := Finset.card_lt_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q)
    (p := fun x : ℤ × ℤ => x.1 + x.2 = c)
  omega
