-- Prove2me | solution 1 for Strehler2026.values_table
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T11:44:08.243715+00:00
-- url     : https://prove2.me/submissions/a9492873-8ff4-4682-affc-e007ad054ae8

import Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound

/-!
Strehler, arXiv:2612.11309v1, §§3 and 5. The wave lists below are the
paper's certificates. The lower bound is the mission's verified Theorem 3.
Only the replay is computational. Its soundness holds for any list of moves.

Related prior work: Meshaal Alenezi's Prove2Me submission for theorem_12_instances
(b7aca86f-dfd8-4a95-ae85-d072e9467bba) also verifies the individual rows.
Here the wave data are transcribed directly from §5 and checked together with
their lengths. We use the public lower_bound theorem for optimality.
-/

open Strehler2026

namespace CardTable

private abbrev Board := List (ℕ × ℕ)

private def piles (xs : Board) : Position :=
  xs.map fun p => ({p.1, p.2} : Multiset ℕ)

private def ordered (x y : ℕ) := (min x y, max x y)

private theorem forget_order (x y : ℕ) :
    ({(ordered x y).1, (ordered x y).2} : Multiset ℕ) = {x, y} := by
  unfold ordered
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right h, max_eq_left h]
    exact Multiset.pair_comm _ _

-- Zero-based boundary. A failed comparison or an invalid index rejects the run.
private def exchange : ℕ → Board → Option Board
  | 0, (a,b) :: (c,d) :: xs =>
    if c < b then some (ordered c a :: ordered b d :: xs) else none
  | i+1, p :: xs => (exchange i xs).map (p :: ·)
  | _, _ => none

private theorem exchange_ok (i : ℕ) (xs ys : Board)
    (h : exchange i xs = some ys) : IsMove (piles xs) (piles ys) := by
  induction i generalizing xs ys with
  | zero =>
    match xs with
    | [] | [_] => simp [exchange] at h
    | (a,b) :: (c,d) :: tail =>
      simp only [exchange] at h
      split at h
      · rename_i lt
        cases h
        refine ⟨[], piles tail, b, c, a, d, (ne_of_lt lt).symm, ?_, ?_⟩
        · simp only [piles, List.map_cons, List.nil_append, Multiset.pair_comm a b]
        · simp only [piles, List.map_cons, List.nil_append, forget_order]
      · contradiction
  | succ i ih =>
    cases xs with
    | nil => simp [exchange] at h
    | cons p ps =>
      simp only [exchange, Option.map_eq_some_iff] at h
      obtain ⟨qs, he, rfl⟩ := h
      obtain ⟨pre, post, x, y, z, w, ne, hp, hq⟩ := ih ps qs he
      refine ⟨({p.1, p.2} : Multiset ℕ) :: pre, post, x, y, z, w, ne, ?_, ?_⟩
      · exact congrArg (List.cons _) hp
      · exact congrArg (List.cons _) hq

private def replay : List ℕ → Board → Option Board
  | [], xs => some xs
  | j :: js, xs => (exchange j xs).bind (replay js)

private theorem replay_ok (js : List ℕ) (xs ys : Board)
    (h : replay js xs = some ys) : ReachIn js.length (piles xs) (piles ys) := by
  induction js generalizing xs with
  | nil =>
    cases h
    exact .refl _
  | cons j js ih =>
    simp only [replay, Option.bind_eq_some_iff] at h
    obtain ⟨zs, he, hr⟩ := h
    exact .step (exchange_ok j xs zs he) (ih zs hr)

-- The paper numbers piles from 1. R traverses the interval to the right,
-- W to the left. Both cross exactly y - x boundaries.
private def R (x y : ℕ) := (List.range (y - x)).map fun i => x - 1 + i
private def W (x y : ℕ) := (R x y).reverse
private def initial (n : ℕ) : Board := (List.range n).map fun i => (n-i, n-i)
private def finalBoard (n : ℕ) : Board := (List.range n).map fun i => (i+1, i+1)

private theorem certify (n k : ℕ) (waves : List (List ℕ)) (hn : 2 ≤ n)
    (check : waves.flatten.length = k ∧
      replay waves.flatten (initial n) = some (finalBoard n))
    (tight : 3 * k < n * (2 * n - 1) + 3) : a n = k := by
  have run := replay_ok _ _ _ check.2
  rw [check.1] at run
  have witness : ReachIn k (start n) (goal n) := by
    simpa [piles, initial, finalBoard, start, goal, List.map_map, Function.comp_def] using run
  have mem : k ∈ {j | ReachIn j (start n) (goal n)} := witness
  have upper : a n ≤ k := Nat.sInf_le mem
  have best : ReachIn (a n) (start n) (goal n) :=
    Nat.sInf_mem (Set.nonempty_of_mem mem)
  have lower := lower_bound n (a n) hn best
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


private def waves9 : List (List ℕ) := [
  W 1 9, W 1 9, W 2 8, W 2 9, R 5 9, R 4 9,
  W 3 5, W 3 7, W 4 6, W 5 8, W 6 8]

private theorem row9 : a 9 = 51 :=
  certify 9 51 waves9 (by decide) (by decide +kernel) (by decide)

private def waves10 : List (List ℕ) := [
  W 1 10, W 1 10, W 2 10, W 2 10, W 3 8, R 6 10,
  W 4 6, W 3 8, W 4 9, W 7 9, W 8 10, R 5 8,
  W 5 7]

private theorem row10 : a 10 = 64 :=
  certify 10 64 waves10 (by decide) (by decide +kernel) (by decide)

private def waves11 : List (List ℕ) := [
  W 1 11, W 1 11, W 2 10, R 4 11, W 2 10, W 3 8,
  R 5 11, R 7 10, W 3 9, R 5 10, R 4 9, R 4 6,
  W 6 8]

private theorem row11 : a 11 = 77 :=
  certify 11 77 waves11 (by decide) (by decide +kernel) (by decide)

private def waves12 : List (List ℕ) := [
  R 1 12, R 1 12, W 1 10, W 1 11, W 2 9, W 3 8,
  W 4 7, W 2 11, R 8 11, R 7 11, W 3 8, W 4 9,
  W 8 10, R 5 8, W 5 7, W 7 10]

private theorem row12 : a 12 = 92 :=
  certify 12 92 waves12 (by decide) (by decide +kernel) (by decide)

private def waves13 : List (List ℕ) := [
  W 1 13, W 1 13, R 2 13, R 2 13, W 2 10, R 5 12,
  R 6 11, R 4 12, R 3 6, W 2 8, W 6 9, R 8 11,
  W 3 5, W 3 6, W 8 10, R 5 10, W 4 7, W 5 8,
  W 7 9]

private theorem row13 : a 13 = 109 :=
  certify 13 109 waves13 (by decide) (by decide +kernel) (by decide)

private def waves14 : List (List ℕ) := [
  W 1 14, W 1 14, W 2 13, W 2 14, W 3 12, W 3 14,
  R 7 14, R 8 13, R 6 14, W 9 10, W 4 8, R 6 9,
  W 9 11, R 10 13, W 10 12, R 7 9, R 5 12, W 4 6,
  W 5 7, R 6 11, R 7 10, W 6 7]

private theorem row14 : a 14 = 126 :=
  certify 14 126 waves14 (by decide) (by decide +kernel) (by decide)

private def waves15 : List (List ℕ) := [
  R 1 15, R 1 15, R 2 14, R 1 14, W 1 11, W 1 12,
  W 2 10, R 6 13, R 7 12, W 3 6, W 3 7, W 4 7,
  R 8 11, R 7 13, R 7 12, R 6 11, W 8 10, R 5 9,
  W 2 6, W 3 7, R 6 8, R 4 10]

private theorem row15 : a 15 = 145 :=
  certify 15 145 waves15 (by decide) (by decide +kernel) (by decide)

private def waves16 : List (List ℕ) := [
  R 1 16, R 1 16, R 1 15, R 1 15, W 1 12, W 1 13,
  W 2 11, R 6 14, R 5 14, R 7 13, W 3 7, W 8 11,
  W 9 10, R 5 9, W 2 7, W 7 12, R 5 9, R 4 8,
  R 4 7, R 3 6, R 10 13, W 6 12, W 7 11, R 8 10,
  W 10 12]

private theorem row16 : a 16 = 166 :=
  certify 16 166 waves16 (by decide) (by decide +kernel) (by decide)

private def waves17 : List (List ℕ) := [
  R 1 4, W 2 3, W 3 5, W 3 6, W 4 7, W 4 8,
  W 5 9, W 5 10, W 6 11, W 6 12, W 7 13, W 7 14,
  W 8 15, W 1 16, W 2 7, W 3 6, W 4 5, W 5 8,
  R 6 8, W 8 17, R 9 17, W 5 8, R 6 8, W 3 5,
  R 4 6, R 2 7, R 1 16, R 8 15, R 7 14, R 7 13,
  R 6 12, R 6 11, R 5 10, R 5 9, R 4 8, R 4 7,
  R 3 6, R 3 5, R 2 4, W 1 3]

private theorem row17 : a 17 = 187 :=
  certify 17 187 waves17 (by decide) (by decide +kernel) (by decide)

private def waves18 : List (List ℕ) := [
  R 1 18, R 1 18, R 2 17, R 1 17, R 3 16, R 1 16,
  W 1 12, W 1 13, W 2 11, W 2 14, R 8 15, W 10 11,
  W 11 12, R 7 8, R 13 14, R 12 13, R 6 15, R 9 14,
  R 5 14, R 4 7, W 3 6, W 3 9, W 6 7, W 7 10,
  W 4 12, R 6 9, R 5 8, W 8 11, R 11 13, W 9 12]

private theorem row18 : a 18 = 210 :=
  certify 18 210 waves18 (by decide) (by decide +kernel) (by decide)

private def waves19 : List (List ℕ) := [
  R 1 19, R 1 19, R 1 18, R 1 18, W 1 15, W 1 16,
  W 2 14, W 2 17, W 3 13, R 8 17, R 7 17, R 9 16,
  R 10 15, R 11 14, W 10 11, R 8 9, R 6 16, W 4 7,
  W 5 8, R 7 15, R 6 14, W 3 9, W 4 7, W 5 8,
  W 6 10, W 11 13, R 8 12, W 7 10, W 8 9, W 9 11,
  R 10 13]

private theorem row19 : a 19 = 235 :=
  certify 19 235 waves19 (by decide) (by decide +kernel) (by decide)

private def waves20 : List (List ℕ) := [
  W 1 20, W 1 20, W 2 19, W 2 20, W 3 18, W 3 20,
  W 4 17, W 4 19, W 5 16, R 10 20, R 9 20, W 5 18,
  W 14 15, R 12 14, W 13 16, W 14 19, R 16 19, R 10 12,
  R 9 14, R 8 13, W 6 9, W 7 10, W 13 16, R 9 13,
  W 6 11, R 15 19, W 13 17, W 7 10, W 8 12, W 9 13,
  W 10 13, W 11 16, W 12 18, W 15 18, R 13 15]

private theorem row20 : a 20 = 260 :=
  certify 20 260 waves20 (by decide) (by decide +kernel) (by decide)

private def waves21 : List (List ℕ) := [
  W 1 21, W 1 21, W 2 20, W 2 21, W 3 19, W 3 21,
  W 4 18, W 4 20, W 5 17, W 5 21, R 11 21, R 12 20,
  R 11 12, R 10 21, W 14 15, R 9 14, R 8 12, R 10 11,
  R 9 10, R 7 11, W 10 16, R 15 20, W 11 17, W 12 16,
  R 16 19, W 14 18, R 16 19, R 15 18, W 6 8, W 7 9,
  W 8 10, W 6 11, W 9 12, R 11 17, W 10 13, R 7 10,
  W 10 12, W 11 14, W 12 16, R 13 16]

private theorem row21 : a 21 = 287 :=
  certify 21 287 waves21 (by decide) (by decide +kernel) (by decide)

private def waves22 : List (List ℕ) := [
  W 1 22, W 1 22, W 2 22, W 2 22, W 3 20, W 3 21,
  W 4 19, W 4 22, W 5 18, W 5 22, W 6 17, R 12 22,
  R 11 22, R 13 21, R 14 20, R 15 19, R 11 13, R 10 13,
  R 9 12, W 12 15, R 14 21, R 13 20, R 8 19, R 8 11,
  R 7 15, W 6 12, W 10 13, W 11 14, R 8 11, W 15 17,
  W 14 18, R 7 16, W 11 13, W 12 14, W 16 18, R 13 16]

private theorem row22 : a 22 = 316 :=
  certify 22 316 waves22 (by decide) (by decide +kernel) (by decide)

private def waves23 : List (List ℕ) := [
  W 1 23, W 1 23, W 2 22, W 2 23, W 3 21, W 3 23,
  W 4 20, W 4 22, W 5 19, W 5 23, W 6 18, R 12 23,
  R 11 23, R 13 22, R 10 22, R 14 21, W 7 13, R 15 20,
  W 8 12, W 9 13, R 16 19, R 14 16, W 6 15, R 13 21,
  R 12 20, R 11 19, W 7 11, W 8 13, R 10 15, W 9 13,
  W 15 18, W 12 14, W 13 15, R 10 13, W 13 15, W 14 17,
  R 15 18]

private theorem row23 : a 23 = 345 :=
  certify 23 345 waves23 (by decide) (by decide +kernel) (by decide)

private def waves25 : List (List ℕ) := [
  R 1 25, W 1 25, R 2 25, W 1 23, R 4 24, R 2 24,
  R 5 23, R 3 23, R 6 22, R 2 22, W 2 16, W 2 18,
  W 3 15, W 3 19, R 11 21, W 4 13, W 5 12, R 13 20,
  R 14 19, W 6 11, W 13 14, W 7 12, W 14 15, W 4 13,
  W 15 16, W 11 14, W 5 17, W 6 18, W 11 15, R 8 11,
  W 15 17, W 15 18, W 16 19, R 13 16, R 18 21, W 16 20,
  W 17 19, R 14 17, R 12 16, W 7 14, R 8 11, W 8 15,
  R 12 15, W 11 12]

private theorem row25 : a 25 = 409 :=
  certify 25 409 waves25 (by decide) (by decide +kernel) (by decide)

private def waves27 : List (List ℕ) := [
  R 1 4, W 2 3, W 3 5, W 3 6, W 4 7, W 4 8,
  W 5 9, W 5 10, W 6 11, W 6 12, W 7 13, W 7 14,
  W 8 15, W 8 16, W 9 17, W 9 18, W 10 19, W 10 20,
  W 11 21, W 11 22, W 12 23, W 12 24, W 13 25, W 1 26,
  W 14 27, R 2 27, W 5 6, W 11 13, W 9 10, W 6 7,
  W 2 4, W 7 8, W 10 11, R 8 10, W 4 5, R 10 12,
  W 5 9, W 6 7, W 2 5, W 7 8, R 5 7, R 8 12,
  W 4 5, W 12 13, W 5 6, W 1 2, R 7 10, W 6 8,
  W 8 9, W 10 11, W 7 8, W 11 12, R 5 7, W 8 9,
  W 4 5, W 9 10, R 3 5, W 9 11, W 5 6, W 8 9,
  R 2 5, W 2 4, R 5 10, W 6 7, R 10 12, W 5 6,
  R 7 10, W 4 5, W 11 13, W 3 4, W 10 11, W 4 6,
  W 5 7, R 7 10, R 6 9, W 4 8, R 13 26, R 13 25,
  R 12 24, R 12 23, R 11 22, R 11 21, R 10 20, R 10 19,
  R 9 18, R 9 17, R 8 16, R 8 15, R 7 14, R 7 13,
  R 6 12, R 6 11, R 5 10, R 5 9, R 4 8, R 4 7,
  R 3 6, R 3 5, R 2 4, W 1 3]

private theorem row27 : a 27 = 477 :=
  certify 27 477 waves27 (by decide) (by decide +kernel) (by decide)

end CardTable

open Strehler2026 CardTable in
theorem solution :
    a 9 = 51 ∧ a 10 = 64 ∧ a 11 = 77 ∧ a 12 = 92 ∧
    a 13 = 109 ∧ a 14 = 126 ∧ a 15 = 145 ∧ a 16 = 166 ∧
    a 17 = 187 ∧ a 18 = 210 ∧ a 19 = 235 ∧ a 20 = 260 ∧
    a 21 = 287 ∧ a 22 = 316 ∧ a 23 = 345 ∧ a 25 = 409 ∧
    a 27 = 477 :=
  ⟨row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row25, row27⟩

