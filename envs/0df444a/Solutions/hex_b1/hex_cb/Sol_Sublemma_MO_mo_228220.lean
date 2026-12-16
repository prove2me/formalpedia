-- Prove2me | solution 1 for Sublemma.MO.mo_228220
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:45:39.759889+00:00
-- url     : https://prove2.me/submissions/07e4930e-6ab1-4a03-9151-d131d7a19314

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

private abbrev count (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n+1) → Fin (n+1))).filter
    (fun f => ∀ i j : Fin (n+1), i ≤ j → f i ≤ f j)).card

set_option maxRecDepth 4096 in
private lemma case0 : count 0=1 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma case1 : count 1=3 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma case2 : count 2=10 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma case3 : count 3=35 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma case4 : count 4=126 := by decide +kernel

theorem solution : ∀ n ∈ Finset.range 5,
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
        (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n := by
  intro n hn
  have hn' : n < 5 := Finset.mem_range.mp hn
  interval_cases n
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
