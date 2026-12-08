-- Prove2me | solution 2 for AvramDividend.Classical.avram_p2_34dbea70_filter_card_eq_enat_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:44.525433+00:00
-- url     : https://prove2.me/submissions/8ccefd2e-d59f-46e2-9112-58773cd93d77

import Mathlib

open Finset
open scoped ENat BigOperators
theorem solution
    {α : Type*} [DecidableEq α]
    (s : Finset α) (marked : α → Prop) [DecidablePred marked] :
    ((s.filter marked).card : ℕ∞) =
      ∑ i ∈ s, (if marked i then (1 : ℕ∞) else 0) := by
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
