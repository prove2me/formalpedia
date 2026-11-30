-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.pinned_h_keeps_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:55:16.100612+00:00
-- url     : https://prove2.me/submissions/118ac8cb-29ab-4eae-bba6-e6d06c1ea9c1

import Theorems.hex_e3.hex_39.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_network
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    R.Valid ∧
    -- after h is pinned, every pair keeps its exact cost 17 and is an optimal rooted side ...
    (∀ i : Fin P, OptimalRoot R 0 {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
      cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17) ∧
    -- ... and the oracle's answer to any pair label in the contraction costs 17 and is an
    -- optimal rooted sink side of the original graph
    (∀ i : Fin P, ∀ t ∈ ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ),
      cut R (O ⟨R, 0, t⟩).shore = 17 ∧ cut G (O ⟨R, 0, t⟩).shore = 17 ∧
      OptimalRoot G 0 (O ⟨R, 0, t⟩).shore) := by
  intro e G C R
  obtain ⟨hV, hpair, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_network P
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV h0C
  have hres' : ∀ X ⊆ C, cut R X = cut G X := hres
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  -- rooted sides of R are rooted sides of G inside C, with the same cut
  have hroot : ∀ X, RootSide R 0 X → X ⊆ C ∧ RootSide G 0 X ∧ cut R X = cut G X := by
    intro X hX
    obtain ⟨hXV, hXne, hX0⟩ := hX
    have hXC : X ⊆ C := by
      intro x hx
      have := hXV hx
      rcases mem_insert.1 this with h | h
      · exact absurd (h ▸ hx) hX0
      · exact h
    exact ⟨hXC, ⟨fun x hx => (mem_sdiff.1 (hXC hx)).1, hXne, hX0⟩, hres' X hXC⟩
  have hpairC : ∀ i : Fin P, ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ) ⊆ C := by
    intro i x hx
    have hxV := (hpair i).1.1.1 hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [C, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨hxV, by omega⟩
  have hpairR : ∀ i : Fin P, OptimalRoot R 0 {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
      cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by
    intro i
    obtain ⟨hR, hv⟩ := hpair i
    have hcR : cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by rw [hres' _ (hpairC i), hv]
    refine ⟨⟨⟨fun x hx => mem_insert_of_mem (hpairC i hx), hR.1.2.1, hR.1.2.2⟩, fun Y hY => ?_⟩, hcR⟩
    obtain ⟨-, hYG, hYc⟩ := hroot Y hY
    rw [hcR, hYc, ← hv]
    exact hR.2 Y hYG
  refine ⟨hRV, hpairR, fun i t ht => ?_⟩
  obtain ⟨hRopt, hcR⟩ := hpairR i
  have htV : t ∈ R.vertices := hRopt.1.1 ht
  have ht0 : (0 : ℕ) ≠ t := by simp only [mem_insert, mem_singleton] at ht; omega
  have hQ : (⟨R, 0, t⟩ : ExactQuery).Valid := ⟨hRV, mem_insert_self _ _, htV, ht0⟩
  have hopt : OptimalPair R 0 t (O ⟨R, 0, t⟩).shore := flowCutAnswer_optimal R 0 t _ _ (hO _ hQ).2
  have hval : cut R (O ⟨R, 0, t⟩).shore = 17 := by
    rw [← hcR]
    exact le_antisymm (hopt.2 _ ⟨hRopt.1, ht⟩) (hRopt.2 _ hopt.1.1)
  obtain ⟨-, hXG, hXc⟩ := hroot _ hopt.1.1
  have hvalG : cut G (O ⟨R, 0, t⟩).shore = 17 := by rw [← hXc, hval]
  refine ⟨hval, hvalG, hXG, fun Y hY => ?_⟩
  rw [hvalG, ← (hpair i).2]
  exact (hpair i).1.2 Y hY
