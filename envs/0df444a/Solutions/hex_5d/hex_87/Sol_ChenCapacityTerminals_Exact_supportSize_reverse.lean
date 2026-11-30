-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.supportSize_reverse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:41:45.254189+00:00
-- url     : https://prove2.me/submissions/d9015e2f-b97b-4cc0-9b6d-6d34308661e1

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace SRAux
theorem sr_weight_reverse_single (G : Network) (a b : ℕ) :
    weight (reverseNetwork G) {a} {b} = weight G {b} {a} := by
  unfold weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, Finset.mem_singleton]
  by_cases h1 : e.head = a <;> by_cases h2 : e.tail = b <;> simp [h1, h2]

theorem sr_coalesce_length_eq_card (G : Network) (r : ℕ) :
    (coalesce G r).arcs.length = ((G.vertices ×ˢ G.vertices).filter fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight G {p.1} {p.2}).card := by
  classical
  unfold coalesce
  simp only [List.length_map]
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList, Multiset.filter_coe, Multiset.coe_card]
  rfl

theorem sr_reverseNetwork_vertices (G : Network) : (reverseNetwork G).vertices = G.vertices := rfl

end SRAux

open SRAux

theorem solution (G : IntegerInput) :
    supportSize ⟨G.n, G.arcs.map fun e => ⟨e.head, e.tail, e.capacity⟩⟩ = supportSize G := by
  classical
  unfold supportSize
  have hnet : (⟨G.n, G.arcs.map fun e => ⟨e.head, e.tail, e.capacity⟩⟩ : IntegerInput).network =
      reverseNetwork G.network := by
    simp [IntegerInput.network, reverseNetwork, List.map_map, Function.comp_def]
  rw [hnet, sr_coalesce_length_eq_card, sr_coalesce_length_eq_card, sr_reverseNetwork_vertices]
  congr 1
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hp
    rw [sr_weight_reverse_single] at h5
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, h5⟩
    simp [IntegerInput.network] at h1 ⊢; omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hq
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, by rw [sr_weight_reverse_single]; exact h5⟩
    simp [IntegerInput.network] at h1 ⊢; omega
