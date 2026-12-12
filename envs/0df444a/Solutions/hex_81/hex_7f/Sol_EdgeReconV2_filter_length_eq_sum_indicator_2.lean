-- Prove2me | solution 2 for EdgeReconV2.filter_length_eq_sum_indicator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:26:34.252165+00:00
-- url     : https://prove2.me/submissions/e994f3cd-e134-4b74-8d00-aa6337bdaf54

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [ih] <;> omega
