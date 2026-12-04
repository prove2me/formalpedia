-- Prove2me | solution 1 for LefebvreLemmas.graph_two_vertices_same_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:58:29.883481+00:00
-- url     : https://prove2.me/submissions/1b0fc0bb-93ae-454c-9b5b-0c53154390eb

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
  classical
  by_cases hz : ∃ z, G.degree z = 0
  · obtain ⟨z, hz⟩ := hz
    have hb (v : V) : G.degree v < Fintype.card V - 1 := by
      by_cases he : v = z
      · subst v
        omega
      · apply (G.degree_lt_card_sub_one v).mpr
        intro h
        have hp := (h he).degree_pos_right
        omega
    let f (v : V) : Fin (Fintype.card V - 1) := ⟨_, hb v⟩
    obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
    exact ⟨u, v, huv, congrArg Fin.val he⟩
  · have hp (v : V) : 0 < G.degree v := Nat.pos_of_ne_zero (fun h => hz ⟨v, h⟩)
    let f (v : V) : Fin (Fintype.card V - 1) := ⟨G.degree v - 1, by have := hp v; have := G.degree_lt_card_verts v; omega⟩
    obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
    have hv : G.degree u - 1 = G.degree v - 1 := congrArg Fin.val he
    exact ⟨u, v, huv, by have := hp u; have := hp v; omega⟩
