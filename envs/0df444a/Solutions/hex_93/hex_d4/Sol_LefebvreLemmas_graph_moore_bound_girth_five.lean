-- Prove2me | solution 1 for LefebvreLemmas.graph_moore_bound_girth_five
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:39.491623+00:00
-- url     : https://prove2.me/submissions/b8f6cf37-f655-4087-b48d-97295ec0f442

import Mathlib

set_option autoImplicit false

open Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.CliqueFree 3)
    (h4 : ∀ u w, u ≠ w → (G.neighborFinset u ∩ G.neighborFinset w).card ≤ 1) (v : V) :
    1 + ∑ w ∈ G.neighborFinset v, G.degree w ≤ Fintype.card V ∧
      ∀ δ, (∀ x, δ ≤ G.degree x) → δ ^ 2 + 1 ≤ Fintype.card V := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    h3 {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  -- the ball of radius two around `v`: each neighbour `w` contributes `w` and its other neighbours
  let B : V → Finset V := fun w => insert w ((G.neighborFinset w).erase v)
  have hBcard : ∀ w ∈ G.neighborFinset v, (B w).card = G.degree w := by
    intro w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).1 hw
    have hpos : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).2 ⟨v, hvw.symm⟩
    have hnot : w ∉ (G.neighborFinset w).erase v := by
      simp
    simp only [B]
    rw [card_insert_of_notMem hnot, card_erase_of_mem ((G.mem_neighborFinset w v).2 hvw.symm),
      G.card_neighborFinset_eq_degree]
    omega
  have hdisj : ∀ w ∈ G.neighborFinset v, ∀ w' ∈ G.neighborFinset v, w ≠ w' →
      Disjoint (B w) (B w') := by
    intro w hw w' hw' hne
    have hvw := (G.mem_neighborFinset v w).1 hw
    have hvw' := (G.mem_neighborFinset v w').1 hw'
    rw [disjoint_left]
    intro x hx hx'
    simp only [B, mem_insert, mem_erase, SimpleGraph.mem_neighborFinset] at hx hx'
    rcases hx with hxw | ⟨hxv, hwx⟩ <;> rcases hx' with hxw' | ⟨hxv', hwx'⟩
    · exact hne (hxw.symm.trans hxw')
    · rw [hxw] at hwx'
      exact tri v w' w hvw' hvw hwx'
    · rw [hxw'] at hwx
      exact tri v w w' hvw hvw' hwx
    · have hsub : ({v, x} : Finset V) ⊆ G.neighborFinset w ∩ G.neighborFinset w' := by
        intro y hy
        rw [mem_insert, mem_singleton] at hy
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hy with rfl | rfl
        · exact ⟨hvw.symm, hvw'.symm⟩
        · exact ⟨hwx, hwx'⟩
      have := card_le_card hsub
      rw [card_pair (Ne.symm hxv)] at this
      have := h4 w w' hne
      omega
  have hv : v ∉ (G.neighborFinset v).biUnion B := by
    rw [mem_biUnion]
    rintro ⟨w, hw, hx⟩
    simp only [B, mem_insert, mem_erase] at hx
    rcases hx with h | ⟨h, _⟩
    · exact G.ne_of_adj ((G.mem_neighborFinset v w).1 hw) h
    · exact h rfl
  have hcard : (insert v ((G.neighborFinset v).biUnion B)).card
      = 1 + ∑ w ∈ G.neighborFinset v, G.degree w := by
    rw [card_insert_of_notMem hv, card_biUnion hdisj, sum_congr rfl hBcard]
    ring
  have h1 : 1 + ∑ w ∈ G.neighborFinset v, G.degree w ≤ Fintype.card V :=
    hcard ▸ card_le_univ _
  refine ⟨h1, fun δ hδ => ?_⟩
  have h2 : ∑ _w ∈ G.neighborFinset v, δ ≤ ∑ w ∈ G.neighborFinset v, G.degree w :=
    sum_le_sum fun w _ => hδ w
  rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree] at h2
  have h5 := hδ v
  nlinarith
