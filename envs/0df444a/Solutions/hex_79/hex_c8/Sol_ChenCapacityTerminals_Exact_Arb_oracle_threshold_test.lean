-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.oracle_threshold_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:29.210161+00:00
-- url     : https://prove2.me/submissions/afef7b57-5bc1-4c7d-a934-374cfebf45ef

import Theorems.hex_d1.hex_02.Thm_ChenCapacityTerminals_Exact_Arb_directed_assignment_network
import Theorems.hex_7c.hex_f2.Thm_ChenCapacityTerminals_Exact_Sched_rooted_min_all_terminals

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (V : Finset ℕ) (hVne : V.Nonempty) (r : ℕ) (hr : r ∉ V) (q : ℝ) (edges : List (Arc × ℝ))
    (hE : ∀ e ∈ edges, e.1.tail ∈ V ∧ e.1.head ∈ V ∧ e.1.tail ≠ e.1.head)
    -- a feasible assignment: shares within [0, c], every load at most q
    (hshare : ∀ e ∈ edges, 0 ≤ e.2 ∧ e.2 ≤ e.1.capacity) :
    let load : ℕ → ℝ := fun v => (edges.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    let D : Network := ⟨insert r V,
      (edges.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (edges.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.1.tail ∈ U ∧ e.1.head ∈ U then e.1.capacity else 0).sum
    (∀ v ∈ V, load v ≤ q) →
    -- one oracle query (D, r, t) per vertex t; a cheapest shore exists ...
    (∃ t ∈ V, ∀ s ∈ V, cut D (O ⟨D, r, t⟩).shore ≤ cut D (O ⟨D, r, s⟩).shore) ∧
    -- ... and it costs less than q exactly when the fractional arboricity exceeds q
    ∀ t ∈ V, (∀ s ∈ V, cut D (O ⟨D, r, t⟩).shore ≤ cut D (O ⟨D, r, s⟩).shore) →
      (cut D (O ⟨D, r, t⟩).shore < q ↔
        ∃ U ⊆ V, 2 ≤ U.card ∧ q * ((U.card : ℝ) - 1) < inside U) := by
  intro load D inside hload
  obtain ⟨hDV, -, -, hiff⟩ :=
    ChenCapacityTerminals.Exact.Arb.directed_assignment_network V r hr q edges hE
  have hDVal : D.Valid := hDV hshare hload
  have hDr : r ∈ D.vertices := mem_insert_self r V
  have hnon : D.vertices.erase r = V := erase_insert hr
  have hne : (D.vertices.erase r).Nonempty := by rw [hnon]; exact hVne
  obtain ⟨hex, hopt⟩ := ChenCapacityTerminals.Exact.Sched.rooted_min_all_terminals O hO D hDVal r hDr hne
  rw [hnon] at hex hopt
  refine ⟨hex, fun t ht hmin => ?_⟩
  have hX := (hopt t ht hmin).1
  rw [← hiff]
  constructor
  · intro hlt; exact ⟨_, hX.1, hlt⟩
  · rintro ⟨U, hU, hlt⟩; exact lt_of_le_of_lt (hX.2 U hU) hlt
