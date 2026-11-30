-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.rooted_min_all_terminals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:20.157446+00:00
-- url     : https://prove2.me/submissions/6712ab74-9ac4-413b-afb3-641b875c4650

import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty) :
    -- a cheapest shore among the r-to-t oracle answers over all nonroots t exists ...
    (∃ t ∈ G.vertices.erase r, ∀ s ∈ G.vertices.erase r,
      cut G (O ⟨G, r, t⟩).shore ≤ cut G (O ⟨G, r, s⟩).shore) ∧
    -- ... and every cheapest shore is a rooted optimum, attaining the minimum of the pair values
    ∀ t ∈ G.vertices.erase r, (∀ s ∈ G.vertices.erase r,
      cut G (O ⟨G, r, t⟩).shore ≤ cut G (O ⟨G, r, s⟩).shore) →
      OptimalRoot G r (O ⟨G, r, t⟩).shore ∧ OptimalPair G r t (O ⟨G, r, t⟩).shore := by
  have hfw : ∀ t ∈ G.vertices.erase r, OptimalPair G r t (O ⟨G, r, t⟩).shore := by
    intro t ht
    have hQ : (⟨G, r, t⟩ : ExactQuery).Valid :=
      ⟨hV, hr, mem_of_mem_erase ht, fun h => ne_of_mem_erase ht h.symm⟩
    exact flowCutAnswer_optimal G r t _ _ (hO _ hQ).2
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hmin⟩ := (G.vertices.erase r).exists_min_image
      (fun t => cut G (O ⟨G, r, t⟩).shore) hn
    exact ⟨t, ht, hmin⟩
  · intro t ht hmin
    refine ⟨⟨(hfw t ht).1.1, fun Y hY => ?_⟩, hfw t ht⟩
    obtain ⟨hYV, ⟨u, huY⟩, hrY⟩ := hY
    have hu : u ∈ G.vertices.erase r := mem_erase.mpr ⟨fun h => hrY (h ▸ huY), hYV huY⟩
    exact le_trans (hmin u hu) ((hfw u hu).2 Y ⟨⟨hYV, ⟨u, huY⟩, hrY⟩, huY⟩)
