-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.gate_partners_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:14.014242+00:00
-- url     : https://prove2.me/submissions/d1f6b3f5-e68c-48b7-b72f-62447e85c050

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Theorems.hex_34.hex_80.Thm_TuzaBelowEightThirds_TuzaEndToEnd_pow_mul_card_filter_local

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


/-- Exact weight 4 for a crossing edge `u ≠ v`:
`8 * |{c | c u ≠ c v}| = 4 * 2^|V|`. -/
theorem cross_weight {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    8 * (Finset.univ.filter (fun c : V → Bool => c u ≠ c v)).card = 4 * 2 ^ Fintype.card V := by
  have h := pow_mul_card_filter_local (emb2 huv) (fun g : Fin 2 → Bool => g 0 ≠ g 1)
  have hcount : (Finset.univ.filter (fun g : Fin 2 → Bool => g 0 ≠ g 1)).card = 2 := by decide
  rw [hcount] at h
  change 2 ^ 2 * (Finset.univ.filter (fun c : V → Bool => c u ≠ c v)).card =
    2 * 2 ^ Fintype.card V at h
  omega

/-- Exact weight 2 for two incident crossing edges (`w, u, v` pairwise distinct):
`8 * |{c | c w ≠ c u ∧ c w ≠ c v}| = 2 * 2^|V|`. -/
theorem two_incident_cross_weight {V : Type*} [Fintype V] [DecidableEq V]
    {w u v : V} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    8 * (Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v)).card =
      2 * 2 ^ Fintype.card V := by
  have h := pow_mul_card_filter_local (emb3 hwu hwv huv)
    (fun g : Fin 3 → Bool => g 0 ≠ g 1 ∧ g 0 ≠ g 2)
  have hcount : (Finset.univ.filter
      (fun g : Fin 3 → Bool => g 0 ≠ g 1 ∧ g 0 ≠ g 2)).card = 2 := by decide
  rw [hcount] at h
  change 2 ^ 3 * (Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v)).card =
    2 * 2 ^ Fintype.card V at h
  omega


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    {w u : V} {S : Finset V} (hwS : w ∉ S) (huS : u ∉ S) (hwu : w ≠ u) :
    8 * (Finset.univ.filter (fun c : V → Bool =>
      c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v)).card ≤
      (if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 3 else 4) *
        2 ^ Fintype.card V := by
  by_cases h0 : S.card = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hS : S = ∅ := Finset.card_eq_zero.mp h0
    subst hS
    simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : S.card = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hwv : w ≠ v := fun h => hwS (by rw [h]; simp)
      have huv : u ≠ v := fun h => huS (by rw [h]; simp)
      have heq : (Finset.univ.filter (fun c : V → Bool =>
          c w ≠ c u ∧ ∃ x ∈ ({v} : Finset V), c w ≠ c x)) =
          Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v) := by
        ext c; simp
      rw [heq, two_incident_cross_weight hwu hwv huv]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : S.card = 2
      · simp only [h2, ↓reduceIte]
        obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp h2
        have hw1 : w ≠ v₁ := fun h => hwS (by rw [h]; simp)
        have hw2 : w ≠ v₂ := fun h => hwS (by rw [h]; simp)
        have hu1 : u ≠ v₁ := fun h => huS (by rw [h]; simp)
        have hu2 : u ≠ v₂ := fun h => huS (by rw [h]; simp)
        have heq : (Finset.univ.filter (fun c : V → Bool =>
            c w ≠ c u ∧ ∃ x ∈ ({v₁, v₂} : Finset V), c w ≠ c x)) =
            Finset.univ.filter (fun c : V → Bool =>
              c w ≠ c u ∧ (c w ≠ c v₁ ∨ c w ≠ c v₂)) := by
          ext c; simp
        rw [heq]
        have h := pow_mul_card_filter_local (emb4 hwu hw1 hw2 hu1 hu2 hv12)
          (fun g : Fin 4 → Bool => g 0 ≠ g 1 ∧ (g 0 ≠ g 2 ∨ g 0 ≠ g 3))
        have hcount : (Finset.univ.filter
            (fun g : Fin 4 → Bool => g 0 ≠ g 1 ∧ (g 0 ≠ g 2 ∨ g 0 ≠ g 3))).card = 6 := by decide
        rw [hcount] at h
        change 2 ^ 4 * (Finset.univ.filter (fun c : V → Bool =>
          c w ≠ c u ∧ (c w ≠ c v₁ ∨ c w ≠ c v₂))).card = 6 * 2 ^ Fintype.card V at h
        omega
      · simp only [h2, ↓reduceIte]
        have hsub : Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v) ⊆
            Finset.univ.filter (fun c : V → Bool => c w ≠ c u) := by
          intro c hc
          rw [Finset.mem_filter] at hc ⊢
          exact ⟨hc.1, hc.2.1⟩
        have hle := Finset.card_le_card hsub
        have hcross := cross_weight (V := V) hwu
        omega
