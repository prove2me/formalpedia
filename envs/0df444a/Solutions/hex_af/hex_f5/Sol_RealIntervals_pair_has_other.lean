-- Prove2me | solution 1 for RealIntervals.pair_has_other
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:34.643454+00:00
-- url     : https://prove2.me/submissions/22257cc0-fcd6-4d21-a958-b4d8e56ee2ef

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_a2.hex_07.Thm_RealIntervals_interior_BoundedInterval
import Theorems.hex_0e.hex_42.Thm_RealIntervals_Icc_diff_Ioo
import Theorems.hex_d0.hex_c0.Thm_RealIntervals_frontier_BoundedInterval
attribute [local simp] RealIntervals.interior_BoundedInterval
attribute [local simp] RealIntervals.Icc_diff_Ioo
attribute [local simp] RealIntervals.frontier_BoundedInterval

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {a b c : ℝ} (ne : a ≠ b) (h : c ∈ ({a, b} : Set ℝ))
    : ∃ (d : ℝ), d ∈ ({a, b} : Set ℝ) ∧ d ≠ c  := by
  simp only [mem_insert_iff, mem_singleton_iff, ne_eq, exists_eq_or_imp, exists_eq_left]
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with ca | cb
  . rw [← ca] at ne; right; exact ne.symm
  . rw [← cb] at ne; left; exact ne
end RealIntervals
