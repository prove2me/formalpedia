-- Prove2me | solution 1 for AirrW2GreedyTreeDist.distQuad_symm_and_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:27:15.692482+00:00
-- url     : https://prove2.me/submissions/21eb778e-690d-47ce-98be-bca1ed21d0bb

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist

open SimpleGraph Finset
open AirrW2GreedyTreeDist

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    distQuad G (fun u => - x u) = distQuad G x ∧
    ((∀ u, 0 ≤ x u) → 0 ≤ distQuad G x) := by
  constructor
  · unfold distQuad
    congr 1; ext u; congr 1; ext v; ring
  · intro hx
    unfold distQuad
    apply Finset.sum_nonneg; intro u _
    apply Finset.sum_nonneg; intro v _
    have h1 : 0 ≤ (G.dist u v : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ x u := hx u
    have h3 : 0 ≤ x v := hx v
    positivity
