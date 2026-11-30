-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.indegree_mass_total_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:25.607056+00:00
-- url     : https://prove2.me/submissions/0a058419-f5e1-4255-b1c2-69df2668ba8f

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma mt_indeg_sum (l : List Arc) (X : Finset ℕ) :
    (∑ v ∈ X, (l.filter fun e => e.head = v).length) = (l.filter fun e => e.head ∈ X).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ v, ((a :: l).filter fun e => e.head = v).length =
        (if a.head = v then 1 else 0) + (l.filter fun e => e.head = v).length := by
      intro v
      by_cases h : a.head = v
      · simp [List.filter_cons, h]; omega
      · simp [List.filter_cons, h]
    simp only [h1, sum_add_distrib, ih]
    rw [Finset.sum_ite_eq]
    by_cases hX : a.head ∈ X
    · simp [List.filter_cons, hX]; omega
    · simp [List.filter_cons, hX]

theorem solution (G : Network) (r : ℕ) :
    -- the indegree mass b(r) = 1, b(v) = 1 + deg⁻(v) at the nonroots satisfies b(V) ≤ n + m = M ...
    mass (indegreeMass G r) G.vertices ≤ G.size ∧
    -- ... with equality once every arc head is a vertex other than r (arcs into r discarded)
    ((∀ e ∈ G.arcs, e.head ∈ G.vertices ∧ e.head ≠ r) →
      mass (indegreeMass G r) G.vertices = G.size) := by
  have hsplit : mass (indegreeMass G r) G.vertices =
      G.vertices.card + ∑ v ∈ G.vertices.erase r, indegree G v := by
    unfold mass
    have : ∀ v, indegreeMass G r v = 1 + (if v = r then 0 else indegree G v) := by
      intro v; unfold indegreeMass; split_ifs <;> simp
    simp only [this, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext v; simp [mem_erase, and_comm]
  have hle : ∑ v ∈ G.vertices.erase r, indegree G v ≤ G.arcs.length := by
    unfold indegree
    rw [mt_indeg_sum]
    exact List.length_filter_le _ _
  refine ⟨?_, fun hheads => ?_⟩
  · rw [hsplit]; unfold Network.size; omega
  · rw [hsplit]; unfold Network.size
    congr 1
    unfold indegree
    rw [mt_indeg_sum, List.filter_eq_self.2]
    intro e he
    simp only [decide_eq_true_eq, mem_erase]
    exact ⟨(hheads e he).2, (hheads e he).1⟩
