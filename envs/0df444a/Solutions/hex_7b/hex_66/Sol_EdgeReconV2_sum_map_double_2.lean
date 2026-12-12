-- Prove2me | solution 2 for EdgeReconV2.sum_map_double
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:26:25.692295+00:00
-- url     : https://prove2.me/submissions/2126a385-46e9-47ae-a537-f266641e4dca

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun a => (L2.map (fun b => f a b)).sum)).sum =
    (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by
  induction L2 with
  | nil => simp only [List.map_nil, List.sum_nil]; induction L1 <;> simp_all
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    clear ih
    induction L1 with
    | nil => simp
    | cons x xs ih2 =>
      simp only [List.map_cons, List.sum_cons]
      omega
