-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.rooted_min_via_pair_flows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:31.905786+00:00
-- url     : https://prove2.me/submissions/291c4a0a-30d7-491f-84e7-15edc709d3bf

import Theorems.hex_e5.hex_84.Thm_ChenCapacityTerminals_Exact_Sched_probe_flow_hits_optimum

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- an optimal rooted sink side exists ...
    (∃ S, OptimalRoot G r S) ∧
    -- ... and testing all nonroots as terminals finds one: some single r-to-t flow has value
    -- λ and its shore is a rooted optimum, while every r-to-t value is at least λ
    ∃ t ∈ G.vertices \ {r}, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ OptimalRoot G r X ∧
      ∀ s ∈ G.vertices \ {r}, ∀ Y, PairSide G r s Y → cut G X ≤ cut G Y := by
  classical
  -- the finite family of rooted sides
  set F := ((G.vertices \ {r}).powerset).filter fun X => X.Nonempty with hF
  have hmemF : ∀ X, X ∈ F ↔ RootSide G r X := by
    intro X
    rw [hF, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hX, hne⟩
      exact ⟨fun x hx => (mem_sdiff.mp (hX hx)).1, hne,
        fun h => (mem_sdiff.mp (hX h)).2 (mem_singleton_self r)⟩
    · rintro ⟨hXV, hne, hrX⟩
      refine ⟨fun x hx => mem_sdiff.mpr ⟨hXV hx, fun h => hrX (mem_singleton.mp h ▸ hx)⟩, hne⟩
  obtain ⟨v, hv⟩ := hn
  have hFne : F.Nonempty := ⟨{v}, (hmemF _).mpr
    ⟨singleton_subset_iff.mpr (mem_sdiff.mp hv).1, singleton_nonempty v,
      fun h => (mem_sdiff.mp hv).2 (mem_singleton.mpr (mem_singleton.mp h).symm)⟩⟩
  obtain ⟨S, hSF, hSmin⟩ := exists_min_image F (cut G) hFne
  have hS : RootSide G r S := (hmemF S).mp hSF
  have hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y := fun Y hY => hSmin Y ((hmemF Y).mpr hY)
  have hT : G.vertices \ {r} ⊆ G.vertices \ {r} := subset_refl _
  obtain ⟨hall, hhit⟩ := Sched.probe_flow_hits_optimum G hV hloop r hr (G.vertices \ {r}) hT S hS hSopt
  obtain ⟨s0, hs0⟩ := hS.2.1
  have hinter : ((G.vertices \ {r}) ∩ S).Nonempty :=
    ⟨s0, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hS.1 hs0, fun h => hS.2.2 (mem_singleton.mp h ▸ hs0)⟩, hs0⟩⟩
  obtain ⟨t, ht, g, X, hbd, hcons, hval, hXopt, hXS, hXmin⟩ := hhit hinter
  refine ⟨⟨S, hS, hSopt⟩, t, ht, g, X, hbd, hcons, hval, hXopt, ⟨hXopt.1.1, hXmin⟩, ?_⟩
  intro s hs Y hY
  rw [hXS]
  exact hall s hs Y hY
