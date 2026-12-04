-- Prove2me | solution 1 for LefebvreLemmas.graph_trace_adj_matrix_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:57:24.958269+00:00
-- url     : https://prove2.me/submissions/eb145a37-c656-47ff-9d48-8d5ebfd0bb97

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R] :
    Matrix.trace (G.adjMatrix R * G.adjMatrix R) = 2 * (G.edgeFinset.card : R) := by
  classical
  change (∑ i, (G.adjMatrix R * G.adjMatrix R) i i) = _
  simp only [SimpleGraph.adjMatrix_mul_self_apply_self]
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : R)) G.sum_degrees_eq_twice_card_edges
