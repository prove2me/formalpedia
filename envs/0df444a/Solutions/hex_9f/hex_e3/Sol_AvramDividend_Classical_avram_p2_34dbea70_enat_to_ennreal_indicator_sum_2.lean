-- Prove2me | solution 2 for AvramDividend.Classical.avram_p2_34dbea70_enat_to_ennreal_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:18.463311+00:00
-- url     : https://prove2.me/submissions/586e1677-7d85-4e5c-9c5d-15ed0bd3f97b

import Mathlib

open Finset
open scoped ENat ENNReal BigOperators
theorem solution
    {α : Type*} [DecidableEq α]
    (s : Finset α) (marked : α → Prop) [DecidablePred marked] :
    ENat.toENNReal
      (∑ i ∈ s, (if marked i then (1 : ℕ∞) else 0)) =
        ∑ i ∈ s, (if marked i then (1 : ℝ≥0∞) else 0) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
