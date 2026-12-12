-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.pascal_odd_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:40:55.718143+00:00
-- url     : https://prove2.me/submissions/f120295c-9501-43ae-a5ed-507f7c01a362

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n m : Nat) :
    (List.range (m + 1)).foldl (fun acc j => acc + binom (n + 1) (2 * j + 1)) 0 =
      sumBinom n (2 * m + 1) := by
  induction m with
  | zero =>
    have hr : List.range 1 = [0] := rfl
    rw [hr]
    simp [sumBinom, binom]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    have h2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h1 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    rw [h2]
    simp only [sumBinom, binom]
    rw [h1]
    omega
