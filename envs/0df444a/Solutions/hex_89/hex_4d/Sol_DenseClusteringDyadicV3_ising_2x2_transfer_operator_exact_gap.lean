-- Prove2me | solution 1 for DenseClusteringDyadicV3.ising_2x2_transfer_operator_exact_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:51:51.415964+00:00
-- url     : https://prove2.me/submissions/44e50c13-d88c-4a6b-ae7b-f97e0b6993cc

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (p q : Int) :
    let T_sc : Mat2 := ⟨p, q, q, p⟩
    let P_one : Mat2 := ⟨1, 1, 1, 1⟩
    let S : Mat2 := Mat2.sub (Mat2.smul 2 T_sc) (Mat2.smul (p + q) P_one)
    (S = ⟨p - q, -(p - q), -(p - q), p - q⟩) ∧
    (Mat2.apply S 1 1 = (0, 0)) ∧
    (Mat2.mul S S = Mat2.smul (2 * (p - q)) S) ∧
    (∀ v1 v2 : Int, normSq2 (Mat2.apply S v1 v2) = 2 * (p - q) * (p - q) * (v1 - v2) * (v1 - v2)) := by
  intro T_sc P_one S
  have hS : S = ⟨p - q, -(p - q), -(p - q), p - q⟩ := by
    change Mat2.sub (Mat2.smul 2 ⟨p, q, q, p⟩) (Mat2.smul (p + q) ⟨1, 1, 1, 1⟩) = ⟨p - q, -(p - q), -(p - q), p - q⟩
    unfold Mat2.sub Mat2.smul; simp; grind
  refine ⟨hS, ?_, ?_, ?_⟩
  · rw [hS]; unfold Mat2.apply; simp; grind
  · rw [hS]; unfold Mat2.mul Mat2.smul; simp; grind
  · intro v1 v2; rw [hS]; unfold normSq2 dot2 Mat2.apply; grind
