-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.leaf_flow_original_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:40.876045+00:00
-- url     : https://prove2.me/submissions/b009ae5d-9b38-4179-9186-acb9f14f730d

import Theorems.hex_0c.hex_37.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_min_cut
import Theorems.hex_6c.hex_c4.Thm_ChenCapacityTerminals_Exact_region_value_transfer
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r t : ℕ) (C X : Finset ℕ) (hG : G.Valid)
    (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (hr : r ∉ C) (hC : C ⊆ G.vertices)
    (hX : OptimalPair G r t X) (hXC : X ⊆ C) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root r
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (Y : Finset ℕ),
      -- one r-to-t flow in the restriction, of value val ...
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      (∀ v ∈ R.vertices, v ≠ r → v ≠ t →
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 0) ∧
      (R.vertices.sum fun u => g u t) - (R.vertices.sum fun w => g t w) = val ∧
      -- ... equal to the original pair value λ(r, t) = f(X) ...
      val = cut G X ∧
      -- ... and its minimum cut is an original minimum r-to-t sink side inside the region
      Y ⊆ C ∧ OptimalPair G r t Y ∧ cut G Y = val := by
  intro R
  have hX' := hX
  obtain ⟨⟨⟨hXV, ⟨x0, hx0⟩, hrX⟩, htX⟩, -⟩ := hX'
  have htC : t ∈ C := hXC htX
  have hrt : r ≠ t := fun h => hr (h ▸ htC)
  have hRV : R.Valid := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨a, ⟨ha, hah⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem hah, (hG a ha).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRloop : ∀ e ∈ R.arcs, e.tail ≠ e.head := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨a, ⟨ha, hah⟩, rfl⟩ := he
    dsimp only
    split_ifs with h
    · exact hloop a ha
    · intro hra
      exact hr (hra ▸ hah)
  obtain ⟨val, g, Y, hbd, hcons, hval, hYside, hcutY, hmin⟩ :=
    Oracle.pair_max_flow_min_cut R hRV hRloop r t (mem_insert_self _ _) (mem_insert_of_mem htC) hrt
  have hYopt : OptimalPair R r t Y := ⟨hYside, fun Z hZ => hcutY ▸ hmin Z hZ⟩
  obtain ⟨hYG, hcutYX⟩ := (region_value_transfer G r t C X hG hr hC hX hXC).2 Y hYopt
  have hYC : Y ⊆ C := by
    obtain ⟨⟨hYR, -, hrY⟩, -⟩ := hYside
    intro y hy
    have := hYR hy
    rw [mem_insert] at this
    rcases this with h | h
    · exact absurd (h ▸ hy) hrY
    · exact h
  have hcutRY : cut R Y = cut G Y := (redirect_restriction G r C (fun _ => 0) hG hr).1 Y hYC
  refine ⟨val, g, Y, hbd, hcons, hval, ?_, hYC, hYG, ?_⟩
  · rw [← hcutY, hcutRY, hcutYX]
  · rw [← hcutY, hcutRY]
