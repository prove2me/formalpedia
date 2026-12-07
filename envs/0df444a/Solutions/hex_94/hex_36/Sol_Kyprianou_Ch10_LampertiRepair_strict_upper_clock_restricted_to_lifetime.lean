-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_upper_clock_restricted_to_lifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:53:05.86152+00:00
-- url     : https://prove2.me/submissions/07725c50-8b9f-4a18-b758-48d48db4bf05

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (S : Set ℝ≥0∞) (L : ℝ≥0∞) :
    (sInf (S ∩ Iio L) = if sInf S < L then sInf S else ⊤) ∧
    (sInf (S ∩ Iio L) < L ↔ sInf S < L) ∧
    (sInf S ≠ L ∨ L = ⊤ → (L < sInf (S ∩ Iio L) ↔ L < sInf S)) := by
  have E : sInf (S ∩ Iio L) = if sInf S < L then sInf S else ⊤ := by
    by_cases h : sInf S < L
    · rw [if_pos h]
      refine le_antisymm ?_ (sInf_le_sInf inter_subset_left)
      apply le_of_forall_gt_imp_ge_of_dense
      intro q hq
      have hh : sInf S < min q L := lt_min hq h
      obtain ⟨t,ht,ht'⟩ := sInf_lt_iff.mp hh
      exact (sInf_le (show t ∈ S ∩ Iio L from ⟨ht,lt_of_lt_of_le ht' (min_le_right _ _)⟩)).trans
        (ht'.le.trans (min_le_left _ _))
    · have hEmpty : S ∩ Iio L = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun t ht => h ((sInf_le ht.1).trans_lt ht.2)
      rw [hEmpty,sInf_empty,if_neg h]
  refine ⟨E,?_,?_⟩
  · rw [E]
    by_cases h : sInf S < L <;> simp [h]
  · intro hn
    rw [E]
    by_cases h : sInf S < L
    · simp [h]
    · rw [if_neg h]
      rcases hn with hn | rfl
      · have ht := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)
        exact ⟨fun _ => ht,fun hh => hh.trans_le le_top⟩
      · simp
