-- Prove2me | solution 1 for Strehler2026.sigma_start_goal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:22:12.57334+00:00
-- url     : https://prove2.me/submissions/d93970c2-33ef-4d8d-bdd3-702aa2e9b893

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib
open Strehler2026

theorem solution (n : ℕ) : sigma n (start n) = goal n ∧ sigma n (goal n) = start n := by
  constructor
  · unfold sigma start goal
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    congr 2 <;> omega
  · unfold sigma start goal
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have h1 : n + 1 - (i + 1) = n - i := by omega
    simp [h1]
