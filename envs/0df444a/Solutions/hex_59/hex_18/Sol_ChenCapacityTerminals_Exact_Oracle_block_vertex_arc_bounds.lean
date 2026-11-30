-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.block_vertex_arc_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:42:07.1296+00:00
-- url     : https://prove2.me/submissions/c5258a72-aa31-4552-b8af-ef3e54fd0021

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTBlockRes

lemma per_net (n M : ℕ) (hM : 0 < M) (H : Network) :
    (H.vertices.card : ℝ) ≤ normalizedSize n M H ∧
      (n : ℝ) * H.arcs.length ≤ M * normalizedSize n M H := by
  unfold normalizedSize
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (0 : ℝ) ≤ (n : ℝ) / M * H.arcs.length := by positivity
  refine ⟨by linarith, ?_⟩
  have h2 : (M : ℝ) * ((n : ℝ) / M * H.arcs.length) = n * H.arcs.length := by
    field_simp
  have h3 : (0 : ℝ) ≤ M * (H.vertices.card : ℝ) := by positivity
  nlinarith

lemma list_bounds (n M : ℕ) (hM : 0 < M) (Hs : List Network) :
    (Hs.map fun H => (H.vertices.card : ℝ)).sum ≤ (Hs.map (normalizedSize n M)).sum ∧
      (n : ℝ) * (Hs.map fun H => (H.arcs.length : ℝ)).sum ≤ M * (Hs.map (normalizedSize n M)).sum := by
  induction Hs with
  | nil => simp
  | cons H Hs ih =>
    obtain ⟨a, b⟩ := per_net n M hM H
    simp only [List.map_cons, List.sum_cons]
    constructor
    · linarith [ih.1]
    · nlinarith [ih.2]

end CCTBlockRes

open CCTBlockRes in
theorem solution (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (c : ℝ) (hc : 0 ≤ c) (Hs : List Network)
    -- every query in the block has normalized size at most c n ...
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ c * n)
    -- ... and the block was closed when its cumulative normalized size first reached n
    (hfirst : (Hs.dropLast.map (normalizedSize n M)).sum < n) :
    -- then the block has fewer than (1 + c) n vertices and fewer than (1 + c) M arcs in total
    ((Hs.map fun H => H.vertices.card).sum : ℝ) < (1 + c) * n ∧
      ((Hs.map fun H => H.arcs.length).sum : ℝ) < (1 + c) * M := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have htot : (Hs.map (normalizedSize n M)).sum < (1 + c) * n := by
    rcases Hs.eq_nil_or_concat with h | ⟨L, H, rfl⟩
    · subst h; simp; positivity
    · rw [List.concat_eq_append] at hfirst hsmall ⊢
      rw [List.dropLast_concat] at hfirst
      have hH := hsmall H (by simp)
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      linarith
  obtain ⟨h1, h2⟩ := list_bounds n M hM Hs
  refine ⟨by linarith, ?_⟩
  have h3 : (n : ℝ) * (Hs.map fun H => (H.arcs.length : ℝ)).sum < n * ((1 + c) * M) := by
    nlinarith
  exact lt_of_mul_lt_mul_left h3 hnr.le
