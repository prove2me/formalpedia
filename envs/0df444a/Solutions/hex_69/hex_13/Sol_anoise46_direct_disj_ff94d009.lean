-- Prove2me | solution 1 for anoise46_direct_disj_ff94d009
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:47.619284+00:00
-- url     : https://prove2.me/submissions/ae3594e0-b175-4012-94a4-8e572b9606ce

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Set

set_option autoImplicit false

theorem solution {α : Type*} [DecidableEq α] (n : ℕ) (F : Finset α)
    (j : α → ℝ)
    (hF : ∀ u ∈ F, j u ∈ Ioc (-1 : ℝ) (-(1 / ((n : ℝ) + 1)))) :
    ∀ (k i l : ℕ) (hil : i ≠ l),
      Disjoint
        (Ioc (-1 : ℝ) (-(1 / ((n : ℝ) + 1))) ∩
          Ioc (-1 + (i : ℝ) / (2 : ℝ) ^ k) (-1 + ((i : ℝ) + 1) / (2 : ℝ) ^ k))
        (Ioc (-1 : ℝ) (-(1 / ((n : ℝ) + 1))) ∩
          Ioc (-1 + (l : ℝ) / (2 : ℝ) ^ k) (-1 + ((l : ℝ) + 1) / (2 : ℝ) ^ k)) := by
  change (let B : Set ℝ := Ioc (-1 : ℝ) (-(1 / ((n : ℝ) + 1))); let C : ℕ → ℕ → Set ℝ := (fun k i => B ∩ Ioc (-1 + (i : ℝ) / (2 : ℝ) ^ k) (-1 + ((i : ℝ) + 1) / (2 : ℝ) ^ k)); (∀ (k i l : ℕ) (hil : i ≠ l), Disjoint (C k i) (C k l)))
  dsimp only
  intro k i l hil
  apply Set.disjoint_left.mpr
  intro x hxi hxl
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  rcases lt_or_gt_of_ne hil with h | h
  · have hnat : i + 1 ≤ l := Nat.succ_le_of_lt h
    have hreal : (i : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hnat
    have hdiv : ((i : ℝ) + 1) / (2 : ℝ) ^ k ≤ (l : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hreal (le_of_lt hp)
    have hi := hxi.2.2
    have hl := hxl.2.1
    linarith
  · have hnat : l + 1 ≤ i := Nat.succ_le_of_lt h
    have hreal : (l : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hnat
    have hdiv : ((l : ℝ) + 1) / (2 : ℝ) ^ k ≤ (i : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hreal (le_of_lt hp)
    have hi := hxi.2.1
    have hl := hxl.2.2
    linarith
