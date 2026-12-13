-- Prove2me | solution 1 for GlobalTheory.IdemSingleSum.sum_mul_sum_orth
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:59.024332+00:00
-- url     : https://prove2.me/submissions/149490fb-1a72-4ded-9c8f-28c93a556402

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R ι : Type} [Ring R] [DecidableEq ι] (f : ι → R) (hid : ∀ i, f i * f i = f i)
    (horth : ∀ i j, i ≠ j → f i * f j = 0) (S S' : Finset ι) :
    (∑ i ∈ S, f i) * (∑ j ∈ S', f j) = ∑ i ∈ S ∩ S', f i := by
  rw [Finset.sum_mul_sum]
  have : ∀ i j, f i * f j = if i = j then f i else 0 := by
    intro i j; split_ifs with h
    · subst h; exact hid i
    · exact horth i j h
  simp only [this]
  simp [Finset.sum_ite_eq, Finset.sum_ite_mem]
