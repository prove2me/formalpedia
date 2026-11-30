-- Prove2me | solution 1 for BN.motzkinStraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:08:47.389145+00:00
-- url     : https://prove2.me/submissions/51638b6c-27f3-4a51-86ac-68c6bbad681d

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_f8.hex_27.Thm_BN_adjMatrix_quadratic_le_turanFactor_of_mem_stdSimplex
import Theorems.hex_e3.hex_f4.Thm_BN_adjMatrix_quadratic_smul
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y ≤ turanFactor G * (∑ i, y i) ^ 2 := by
  by_cases h0 : ∑ i, y i = 0
  · have hy0 : y = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).1 h0 i (Finset.mem_univ i)
    simp [hy0]
  · have hV : Nonempty V := by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      exact ⟨i⟩
    haveI := hV
    set σ := ∑ i, y i
    have hσpos : 0 < σ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hy i) (Ne.symm h0)
    set z : V → ℝ := σ⁻¹ • y
    have hz : z ∈ stdSimplex ℝ V := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.2 hσpos.le) (hy i), ?_⟩
      change ∑ i, σ⁻¹ * y i = 1
      rw [← Finset.mul_sum, inv_mul_cancel₀ h0]
    have hzle := adjMatrix_quadratic_le_turanFactor_of_mem_stdSimplex (G := G) hz
    have hscale : z ⬝ᵥ G.adjMatrix ℝ *ᵥ z = σ⁻¹ ^ 2 * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) :=
      adjMatrix_quadratic_smul σ⁻¹ y
    have : y ⬝ᵥ G.adjMatrix ℝ *ᵥ y = σ ^ 2 * (z ⬝ᵥ G.adjMatrix ℝ *ᵥ z) := by
      rw [hscale]
      field_simp [h0]
    rw [this]
    exact (mul_le_mul_of_nonneg_left hzle (sq_nonneg σ)).trans_eq (mul_comm _ _)
end BN
