-- Prove2me | solution 1 for EdgeReconV2.filter_length_eq_sum_indicator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:26:24.797842+00:00
-- url     : https://prove2.me/submissions/7e6deedd-023c-4787-a4c2-a3b11d743c95

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x = true <;> simp [List.filter_cons, h, ih] <;> omega
