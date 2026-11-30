-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.optima_exist_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:18.375689+00:00
-- url     : https://prove2.me/submissions/fc722552-ac1a-4fc2-8cba-23735924663f

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r s t : ℕ) :
    -- a rooted minimum sink side exists iff there is a nonroot vertex
    ((∃ X, OptimalRoot G r X) ↔ (G.vertices.erase r).Nonempty) ∧
    -- a minimum s-t sink side exists iff s ≠ t and t is a vertex
    ((∃ X, OptimalPair G s t X) ↔ s ≠ t ∧ t ∈ G.vertices) ∧
    -- a global minimum cut exists iff there are two distinct vertices
    ((∃ X, OptimalGlobal G X) ↔ 1 < G.vertices.card) := by
  classical
  -- generic: a predicate on subsets of V with a witness has a cut-minimizing witness
  have gen : ∀ P : Finset ℕ → Prop, (∀ X, P X → X ⊆ G.vertices) → (∃ X, P X) →
      ∃ X, P X ∧ ∀ Y, P Y → cut G X ≤ cut G Y := by
    intro P hP ⟨X0, hX0⟩
    obtain ⟨X, hX, hmin⟩ := (G.vertices.powerset.filter P).exists_min_image (fun X => cut G X)
      ⟨X0, mem_filter.2 ⟨mem_powerset.2 (hP X0 hX0), hX0⟩⟩
    rw [mem_filter] at hX
    exact ⟨X, hX.2, fun Y hY => hmin Y (mem_filter.2 ⟨mem_powerset.2 (hP Y hY), hY⟩)⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨X, ⟨hXV, ⟨v, hv⟩, hrX⟩, -⟩
    exact ⟨v, mem_erase.2 ⟨fun h => hrX (h ▸ hv), hXV hv⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨X, hX, hmin⟩ := gen (RootSide G r) (fun X h => h.1)
      ⟨{v}, singleton_subset_iff.2 (mem_of_mem_erase hv), singleton_nonempty v,
        fun h => ne_of_mem_erase hv (mem_singleton.1 h).symm⟩
    exact ⟨X, hX, hmin⟩
  · rintro ⟨X, ⟨⟨hXV, -, hsX⟩, htX⟩, -⟩
    exact ⟨fun h => hsX (h ▸ htX), hXV htX⟩
  · rintro ⟨hst, ht⟩
    obtain ⟨X, hX, hmin⟩ := gen (PairSide G s t) (fun X h => h.1.1)
      ⟨{t}, ⟨singleton_subset_iff.2 ht, singleton_nonempty t,
        fun h => hst (mem_singleton.1 h)⟩, mem_singleton_self t⟩
    exact ⟨X, hX, hmin⟩
  · rintro ⟨X, ⟨hXV, ⟨v, hv⟩, hne⟩, -⟩
    by_contra h
    push_neg at h
    have h1 : G.vertices = {v} := by
      rw [Finset.card_le_one_iff_subset_singleton] at h
      obtain ⟨w, hw⟩ := h
      have := hw (hXV hv)
      rw [mem_singleton] at this
      subst this
      exact Finset.Subset.antisymm hw (singleton_subset_iff.2 (hXV hv))
    exact hne (Finset.Subset.antisymm hXV (by rw [h1]; exact singleton_subset_iff.2 hv))
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    obtain ⟨X, hX, hmin⟩ := gen (GlobalSide G) (fun X h => h.1)
      ⟨{a}, singleton_subset_iff.2 ha, singleton_nonempty a,
        fun h' => hab (mem_singleton.1 (h' ▸ hb)).symm⟩
    exact ⟨X, hX, hmin⟩
