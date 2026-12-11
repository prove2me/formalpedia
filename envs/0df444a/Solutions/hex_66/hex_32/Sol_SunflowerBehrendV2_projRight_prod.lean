-- Prove2me | solution 1 for SunflowerBehrendV2.projRight_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:56:10.263371+00:00
-- url     : https://prove2.me/submissions/d2a4f9d3-1841-4ea2-a877-225885f756a7

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {U : Nat} {A B : List Nat} (hA : ∀ x ∈ A, x < U) :
    projRight U (A ++ shiftSet U B) = B := by
  unfold projRight
  rw [List.filter_append]
  have h1 : A.filter (fun x => decide (U ≤ x)) = [] := by
    induction A with
    | nil => rfl
    | cons a rest ih =>
        have hle : ¬ (U ≤ a) := by have := hA a (List.mem_cons_self ..); omega
        simp only [List.filter_cons, decide_eq_false hle, Bool.false_eq_true, ite_false]
        exact ih (fun x hx => hA x (List.mem_cons_of_mem a hx))
  have h2 : (shiftSet U B).filter (fun x => decide (U ≤ x)) = shiftSet U B := by
    induction B with
    | nil => rfl
    | cons b rest ih =>
        have hle : U ≤ b + U := by omega
        simp only [shiftSet, List.map_cons, List.filter_cons, decide_eq_true hle, ite_true] at ih ⊢
        rw [ih]
  rw [h1, h2, List.nil_append]
  clear h1 h2
  induction B with
  | nil => rfl
  | cons b rest ih =>
      simp only [shiftSet, List.map_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih]
