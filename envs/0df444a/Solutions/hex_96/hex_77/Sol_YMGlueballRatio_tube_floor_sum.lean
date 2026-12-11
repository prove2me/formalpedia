-- Prove2me | solution 1 for YMGlueballRatio.tube_floor_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:24:23.057242+00:00
-- url     : https://prove2.me/submissions/f93f2e2f-b5c3-43c6-b1ed-469ce9f7dad9

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : (T : Nat) -> (s : Nat -> Nat) -> (forall t, s t >= 4) ->
    (List.range T).foldl (fun acc t => acc + s t) 0 >= 4 * T := by
  intro T s hs
  have hgen : forall (n init : Nat), (List.range n).foldl (fun acc t => acc + s t) init >= init + 4 * n := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have h1 := ih init
      have h2 := hs m
      omega
  have h0 := hgen T 0
  omega
