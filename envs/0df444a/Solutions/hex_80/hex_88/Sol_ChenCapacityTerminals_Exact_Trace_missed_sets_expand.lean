-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.missed_sets_expand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:06.285963+00:00
-- url     : https://prove2.me/submissions/a83b9c69-ed5e-4588-8536-e067aa668575

import Theorems.hex_40.hex_be.Thm_ChenCapacityTerminals_Exact_Trace_pinned_conditioning_rate
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (P : ℕ) (hP : 0 < P) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- every set of vertices missed by the initial terminal set {h} (and avoiding the root r = 0)
    -- pays for its size and for its indegree mass in the ORIGINAL graph ...
    ∀ X ⊆ G.vertices, (0 : ℕ) ∉ X → (1 : ℕ) ∉ X →
      (17 / 2 : ℝ) * X.card ≤ cut G X ∧
      (17 / 5 : ℝ) * (mass (fun n => if n % 2 = 0 then 3 else 2) X : ℝ) ≤ cut G X ∧
      -- ... in particular f(X) ≥ (L/2) |X| at the reference scale L = 16
      (16 / 2 : ℝ) * X.card ≤ cut G X := by
  intro e G X hXV h0 h1
  let C : Finset ℕ := G.vertices \ {0, 1}
  let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
      (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
  have hV : G.Valid := by
    intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV h0C
  have hres' : ∀ Y ⊆ C, cut R Y = cut G Y := hres
  have hXC : X ⊆ C := by
    intro n hn
    simp only [C, mem_sdiff, mem_insert, mem_singleton]
    refine ⟨hXV hn, ?_⟩
    rintro (rfl | rfl)
    · exact h0 hn
    · exact h1 hn
  have hXR : X ⊆ R.vertices \ {0} := by
    intro n hn
    simp only [R, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨Or.inr (hXC hn), fun h => h0 (h ▸ hn)⟩
  obtain ⟨hb, hu, -, -⟩ := Trace.pinned_conditioning_rate P hP
  have hb' : Conditioned R 0 (fun n => if n % 2 = 0 then 3 else 2) (17 / 5) := hb
  have hu' : Conditioned R 0 (fun _ => 1) (17 / 2) := hu
  have c1 := hu' X hXR
  have c2 := hb' X hXR
  rw [hres' X hXC] at c1 c2
  have hm : (mass (fun _ => 1) X : ℝ) = X.card := by simp [mass]
  rw [hm] at c1
  refine ⟨c1, c2, ?_⟩
  have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  nlinarith
