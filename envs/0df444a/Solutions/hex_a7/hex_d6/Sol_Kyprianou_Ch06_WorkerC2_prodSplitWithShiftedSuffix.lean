-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.prodSplitWithShiftedSuffix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:01:36.252159+00:00
-- url     : https://prove2.me/submissions/7342ed91-5009-4c52-b5ad-1b890539933a

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) (j k : Nat) : ∏ i ∈ Finset.range (j + 1 + k), f i = (∏ i ∈ Finset.range (j + 1), f i) * ∏ i ∈ Finset.range k, f (j + (i + 1)) := by
  have hb : ∏ i ∈ Finset.range (j + 1 + k), f i = (∏ i ∈ Finset.range (j + 1), f i) * ∏ i ∈ Finset.range k, f (j + 1 + i) :=
    Finset.prod_range_add f (j + 1) k
  have hs : ∏ i ∈ Finset.range k, f (j + 1 + i) = ∏ i ∈ Finset.range k, f (j + (i + 1)) := by
    apply Finset.prod_congr rfl
    intro i _
    have h : j + 1 + i = j + (i + 1) := by omega
    rw [h]
  rw [hs] at hb
  exact hb
