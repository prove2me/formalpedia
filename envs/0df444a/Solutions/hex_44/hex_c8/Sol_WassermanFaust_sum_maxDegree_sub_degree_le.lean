-- Prove2me | solution 1 for WassermanFaust.sum_maxDegree_sub_degree_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:09:35.531968+00:00
-- url     : https://prove2.me/submissions/cf2b4a26-d1ad-4de4-b3c9-aee31b3e2544

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

section
open Finset SimpleGraph

namespace WassermanFaust

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [Nonempty V] in
/-- `∑ᵢ [d(n*) - d(nᵢ)] + 2L = g · d(n*)`, where `L` is the number of lines. -/
lemma degreeSpread_add_two_mul_card_edges :
    degreeSpread G + 2 * #G.edgeFinset = Fintype.card V * G.maxDegree := by
  rw [degreeSpread, ← sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  rw [sum_congr rfl fun v _ => Nat.sub_add_cancel (G.degree_le_maxDegree v), sum_const,
    card_univ, smul_eq_mul]

/-- A graph has at least as many lines as its largest degree. -/
lemma maxDegree_le_card_edges : G.maxDegree ≤ #G.edgeFinset := by
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  rw [hr, ← card_incidenceFinset_eq_degree]
  exact card_le_card (G.incidenceFinset_subset r)

end WassermanFaust
end

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem solution :
    degreeSpread G ≤ (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have h1 := degreeSpread_add_two_mul_card_edges G
  have h2 := maxDegree_le_card_edges G
  have h3 := G.maxDegree_lt_card_verts
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hg | hg
  · have : G.maxDegree = 0 := by omega
    rw [this, mul_zero] at h1; omega
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨_, (Nat.sub_add_cancel hg).symm⟩
    rw [hn] at h1 h3 ⊢
    simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
    nlinarith
