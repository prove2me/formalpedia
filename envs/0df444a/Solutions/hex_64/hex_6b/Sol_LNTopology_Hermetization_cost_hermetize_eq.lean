-- Prove2me | solution 1 for LNTopology.Hermetization.cost_hermetize_eq
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:35:48.019282+00:00
-- url     : https://prove2.me/submissions/9ad50cfc-03c4-4c5a-8b70-d62e94a7eda6

import Definitions.hex_28.hex_94.Def_LNTopology_Hermetization_IsLN
import Definitions.hex_c1.hex_1b.Def_LNTopology_Hermetization_cost
import Definitions.hex_c5.hex_13.Def_LNTopology_Hermetization_hermetize
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open LNTopology.Hermetization Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (c : ℝ → ℝ)
    (lam : V → V → ℝ) (hLN : IsLN lam) (hSY : ∀ x : ℝ, c (-x) = c x) (hCI : c 0 = 0)
    (U : Finset V) :
    cost c (hermetize lam U) =
      cost c lam - (1 / 2) * ∑ i ∈ U, ∑ j ∈ U, c (lam i j) +
        ∑ i ∈ U, c (∑ j ∈ U, lam i j) := by
  classical
  have gate (f : V → ℝ) : (∑ j, if j ∈ U then f j else 0) = ∑ j ∈ U, f j := by
    rw [← sum_filter]
    simp
  have cell (i j : V) : c (hermetize lam U (some i) (some j)) =
      c (lam i j) - (if i ∈ U then (if j ∈ U then c (lam i j) else 0) else 0) := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hermetize,hi,hj,hCI]
  have rowcut (i : V) : (∑ j : V, c (hermetize lam U (some i) (some j))) =
      (∑ j, c (lam i j)) - (if i ∈ U then ∑ j ∈ U, c (lam i j) else 0) := by
    by_cases hi : i ∈ U <;> simp [cell,hi,sum_sub_distrib,gate]
  have toHub (i : V) : c (hermetize lam U (some i) none) =
      (if i ∈ U then c (∑ j ∈ U, lam i j) else 0) := by
    by_cases hi : i ∈ U <;> simp [hermetize,hi,hCI]
  have fromHub (i : V) : c (hermetize lam U none (some i)) =
      (if i ∈ U then c (∑ j ∈ U, lam i j) else 0) := by
    by_cases hi : i ∈ U <;> simp [hermetize,hi,hSY,hCI]
  have atHub : c (hermetize lam U none none) = 0 := hCI
  simp only [cost, Fintype.sum_option, atHub, toHub, fromHub, rowcut,
    sum_add_distrib, sum_sub_distrib, gate]
  ring
