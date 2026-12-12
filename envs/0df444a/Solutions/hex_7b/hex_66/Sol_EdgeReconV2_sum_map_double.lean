-- Prove2me | solution 1 for EdgeReconV2.sum_map_double
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:26:17.799831+00:00
-- url     : https://prove2.me/submissions/3b9f1742-6b8e-4ce6-aa52-1322b2948e80

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun a => (L2.map (fun b => f a b)).sum)).sum =
    (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction L2 with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction L2 with
    | nil => simp
    | cons b bs ih2 =>
      simp only [List.map_cons, List.sum_cons]
      omega
