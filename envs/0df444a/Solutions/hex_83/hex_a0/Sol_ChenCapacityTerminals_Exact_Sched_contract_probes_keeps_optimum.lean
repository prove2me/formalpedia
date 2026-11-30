-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.contract_probes_keeps_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:28.30635+00:00
-- url     : https://prove2.me/submissions/733f7a6a-5923-4342-8797-b13a6ab382e4

import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (A : Finset ℕ)
    (S0 : Finset ℕ) (hS0 : OptimalRoot G r S0) :
    -- contract the probed vertices A, together with r, to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- if every rooted optimum avoids A, the contraction has exactly the same rooted optima ...
    ((∀ S, OptimalRoot G r S → Disjoint S A) →
      (∀ X, OptimalRoot R r X → OptimalRoot G r X) ∧ (∀ S, OptimalRoot G r S → OptimalRoot R r S)) ∧
    -- ... so, without testing which case holds, the cheaper of a probe shore X0 and a
    -- contracted optimum X is a rooted optimum of G, whenever X0 is already optimal
    -- or every rooted optimum avoids A
    (∀ X0 X, RootSide G r X0 → OptimalRoot R r X →
      (OptimalRoot G r X0 ∨ ∀ S, OptimalRoot G r S → Disjoint S A) →
      OptimalRoot G r (if cut G X0 ≤ cut G X then X0 else X)) := by
  intro C R
  have hrC : r ∉ C := by simp [C]
  have hcut : ∀ X ⊆ C, cut R X = cut G X := (redirect_restriction G r C (fun _ => 0) hV hrC).1
  have hCV : C ⊆ G.vertices := sdiff_subset
  -- rooted sides of R are exactly the rooted sides of G inside C
  have hsideR : ∀ X, RootSide R r X → X ⊆ C ∧ RootSide G r X := by
    rintro X ⟨hXR, hne, hrX⟩
    have hXC : X ⊆ C := by
      intro x hx
      have := hXR hx
      rcases mem_insert.1 this with h | h
      · exact absurd (h ▸ hx) hrX
      · exact h
    exact ⟨hXC, hXC.trans hCV, hne, hrX⟩
  have hsideG : ∀ X ⊆ C, RootSide G r X → RootSide R r X := by
    rintro X hXC ⟨-, hne, hrX⟩
    exact ⟨hXC.trans (subset_insert _ _), hne, hrX⟩
  have hOptSub : ∀ S, OptimalRoot G r S → Disjoint S A → S ⊆ C := by
    intro S hS hSA x hx
    have hxV := hS.1.1 hx
    refine mem_sdiff.2 ⟨hxV, ?_⟩
    simp only [mem_union, mem_singleton, not_or]
    exact ⟨fun h => Finset.disjoint_left.1 hSA hx h, fun h => hS.1.2.2 (h ▸ hx)⟩
  have part1 : (∀ S, OptimalRoot G r S → Disjoint S A) →
      (∀ X, OptimalRoot R r X → OptimalRoot G r X) ∧ (∀ S, OptimalRoot G r S → OptimalRoot R r S) := by
    intro hAv
    have hS0C := hOptSub S0 hS0 (hAv S0 hS0)
    refine ⟨fun X hX => ?_, fun S hS => ?_⟩
    · obtain ⟨hXC, hXG⟩ := hsideR X hX.1
      refine ⟨hXG, fun Y hY => ?_⟩
      have h1 := hX.2 S0 (hsideG S0 hS0C hS0.1)
      rw [hcut X hXC, hcut S0 hS0C] at h1
      exact le_trans h1 (hS0.2 Y hY)
    · have hSC := hOptSub S hS (hAv S hS)
      refine ⟨hsideG S hSC hS.1, fun Y hY => ?_⟩
      obtain ⟨hYC, hYG⟩ := hsideR Y hY
      rw [hcut S hSC, hcut Y hYC]
      exact hS.2 Y hYG
  refine ⟨part1, ?_⟩
  intro X0 X hX0 hX hcase
  obtain ⟨hXC, hXG⟩ := hsideR X hX.1
  rcases hcase with hopt | hAv
  · split_ifs with h
    · exact hopt
    · push_neg at h
      exact ⟨hXG, fun Y hY => le_trans h.le (hopt.2 Y hY)⟩
  · have hXopt := (part1 hAv).1 X hX
    split_ifs with h
    · exact ⟨hX0, fun Y hY => le_trans h (hXopt.2 Y hY)⟩
    · exact hXopt
