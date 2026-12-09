-- Prove2me | solution 1 for Casey2026.pav_insert
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:14:29.291467+00:00
-- url     : https://prove2.me/submissions/b0f2b68a-33eb-41fb-9610-b9351a55a8e6

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {X : Finset C} {c : C} (hc : c ∉ X) :
    PAV E (insert c X) - PAV E X =
      ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E X i + 1) := by
  rw [PAV, PAV, ← Finset.sum_sub_distrib, approversIn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · have hs : sat E (insert c X) i = sat E X i + 1 := by
      unfold sat
      rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp [hc])]
    rw [hs, harmonic_succ]
    push_cast
    ring
  · have hs : sat E (insert c X) i = sat E X i := by
      unfold sat
      rw [Finset.inter_insert_of_notMem h]
    rw [hs]
    ring


