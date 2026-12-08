-- Prove2me | solution 2 for AvramDividend.Classical.avram_p2_34dbea70_filter_card_eq_ennreal_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:50.997675+00:00
-- url     : https://prove2.me/submissions/e83ed25e-e371-4107-867d-c2d437338900

import Mathlib

open Finset
open scoped ENNReal BigOperators
theorem solution
    {α : Type*} [DecidableEq α]
    (s : Finset α) (marked : α → Prop) [DecidablePred marked] :
    ((s.filter marked).card : ℝ≥0∞) =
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
