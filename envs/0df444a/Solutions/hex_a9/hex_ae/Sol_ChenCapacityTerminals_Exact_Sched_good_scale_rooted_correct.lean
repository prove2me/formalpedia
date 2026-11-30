-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.good_scale_rooted_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:29:35.512268+00:00
-- url     : https://prove2.me/submissions/bc710707-c620-4872-9f7f-2af2976f9605

import Theorems.hex_66.hex_3f.Thm_ChenCapacityTerminals_Exact_Sched_pinned_pair_flow_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (r : ℕ)
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y)
    -- the batches J 0, ..., J K; the last one tests every remaining vertex
    (J : ℕ → Finset ℕ) (K : ℕ) (hcover : ∀ v ∈ S, ∃ k ≤ K, v ∈ J k) :
    -- before batch k the vertices of the earlier batches are pinned; the region and contraction
    let C : ℕ → Finset ℕ := fun k => G.vertices \ ((range k).biUnion J ∪ {r})
    let R : ℕ → Network := fun k => ⟨insert r (C k), (G.arcs.filter (fun e => e.head ∈ C k)).map
        (fun e => ⟨if e.tail ∈ C k then e.tail else r, e.head, e.capacity⟩)⟩
    -- some batch k tests a vertex t ∈ S while all its pins lie outside S, and a single flow
    -- from the contracted root to t returns a global rooted minimum cut
    ∃ k ≤ K, ∃ t ∈ J k, t ∈ S ∧ Disjoint ((range k).biUnion J) S ∧
      ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
        (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight (R k) {u} {v}) ∧
        (∀ v ∈ (R k).vertices, v ≠ r → v ≠ t →
          ((R k).vertices.sum fun u => g u v) - ((R k).vertices.sum fun w => g v w) = 0) ∧
        ((R k).vertices.sum fun u => g u t) - ((R k).vertices.sum fun w => g t w) = cut G S ∧
        X ⊆ C k ∧ t ∈ X ∧ OptimalRoot G r X := by
  intro C R
  classical
  obtain ⟨-, ⟨v0, hv0⟩, -⟩ := id hS
  have hex : ∃ k, (J k ∩ S).Nonempty := by
    obtain ⟨k, -, hk⟩ := hcover v0 hv0
    exact ⟨k, v0, mem_inter.mpr ⟨hk, hv0⟩⟩
  let k := Nat.find hex
  have hkK : k ≤ K := by
    obtain ⟨k', hk'K, hk'⟩ := hcover v0 hv0
    exact (Nat.find_min' hex ⟨v0, mem_inter.mpr ⟨hk', hv0⟩⟩).trans hk'K
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  obtain ⟨htJ, htS⟩ := mem_inter.mp ht
  have hdisj : Disjoint ((range k).biUnion J) S := by
    rw [disjoint_left]
    intro x hx hxS
    rw [mem_biUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact Nat.find_min hex (mem_range.mp hj) ⟨x, mem_inter.mpr ⟨hxj, hxS⟩⟩
  obtain ⟨g, X, hbd, hcons, hval, hXC, htX, hXroot, -, hXopt⟩ :=
    Sched.pinned_pair_flow_optimal G hV hloop r S hS hSopt ((range k).biUnion J) hdisj t htS
  exact ⟨k, hkK, t, htJ, htS, hdisj, g, X, hbd, hcons, hval, hXC, htX, hXroot, hXopt⟩
