-- Prove2me | solution 1 for ExpansionBudgetDAG.capped_sizes_match_literal_expansion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-29T12:29:04.890832+00:00
-- url     : https://prove2.me/submissions/2bc15b07-8c7b-4630-8b56-8178bb865454

import Definitions.hex_8d.hex_87.Def_ExpansionBudgetDAG

open ExpansionBudgetDAG

private def cut (B : Nat) (x : List Unit) : Nat := min (B+1) x.length

private theorem lookup_cut (B : Nat) (t : List (List Unit)) (r : Nat) :
    prior 0 (t.map (cut B)) r = cut B (prior [] t r) := by
  induction t generalizing r with
  | nil => rfl
  | cons a t ih =>
    cases r with
    | zero => rfl
    | succ r => exact ih r

private theorem node_cut (B : Nat) (t : List (List Unit)) (x : Node) :
    countNode B (t.map (cut B)) x = cut B (expandNode t x) := by
  obtain ⟨k, refs⟩ := x
  unfold countNode expandNode
  induction refs with
  | nil => simp [cut]
  | cons r rs ih =>
    dsimp only at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, ih, lookup_cut]
    simp only [cut, List.length_append]
    omega

private theorem table_cut (B : Nat) (xs : List Node) (t : List (List Unit)) :
    xs.foldl (fun acc x => countNode B acc x :: acc) (t.map (cut B)) =
    (xs.foldl (fun acc x => expandNode acc x :: acc) t).map (cut B) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, node_cut]
    exact ih (expandNode t x :: t)

theorem solution (budget : Nat) (nodes : List ExpansionBudgetDAG.Node) :
    ExpansionBudgetDAG.boundedSizes budget nodes =
      (ExpansionBudgetDAG.expansions nodes).map (fun s => min (budget+1) s.length) :=
  table_cut budget nodes []
