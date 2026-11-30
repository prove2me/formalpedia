-- Prove2me | solution 1 for BN.adjMatrix_quadratic_le_turanFactor_of_isClique_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:48:23.975651+00:00
-- url     : https://prove2.me/submissions/b901cb75-178c-403e-84f8-e2da41915b3a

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
import Theorems.hex_e0.hex_4c.Thm_BN_sum_sq_sub_sum_sq_le_finset
import Theorems.hex_37.hex_a0.Thm_BN_adjMatrix_quadratic_eq_sum_sq_sub_of_isClique
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution
    {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V)
    (hc : G.IsClique {v | y v ≠ 0}) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y ≤ turanFactor G := by
  set s := Finset.univ.filter (fun v => y v ≠ 0)
  have hs_set : (s : Set V) = {v | y v ≠ 0} := by ext; simp [s]
  have hs : G.IsClique (s : Set V) := by simpa [hs_set] using hc
  have hsupp : ∀ v, y v ≠ 0 → v ∈ s := by intro v hv; simp [s, hv]
  have hquad := adjMatrix_quadratic_eq_sum_sq_sub_of_isClique hs hsupp
  have hsne : s.Nonempty := by
    have h1 : ∑ i, y i = 1 := hy.2
    have : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h1
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simp [s, hi]⟩
  have hk : 1 ≤ s.card := Finset.one_le_card.mpr hsne
  have hsum : ∑ i, y i = ∑ i ∈ s, y i :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        simp [s] at hi; simp [hi]).symm
  have hsq : ∑ i, y i ^ 2 = ∑ i ∈ s, y i ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        simp [s] at hi; simp [hi]).symm
  have hcs := sum_sq_sub_sum_sq_le_finset s y hk
  have hω : s.card ≤ G.cliqueNum := hs.card_le_cliqueNum
  have hkpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hinv : 1 / (G.cliqueNum : ℝ) ≤ 1 / (s.card : ℝ) :=
    one_div_le_one_div_of_le hkpos (Nat.cast_le.mpr hω)
  have hy1s : ∑ i ∈ s, y i = 1 := by rw [← hsum, hy.2]
  calc
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y
      = (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := hquad
    _ = (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2 := by rw [hsum, hsq]
    _ ≤ (1 - 1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 := hcs
    _ = (1 - 1 / (s.card : ℝ)) * 1 ^ 2 := by rw [hy1s]
    _ = 1 - 1 / (s.card : ℝ) := by ring
    _ ≤ 1 - 1 / (G.cliqueNum : ℝ) := sub_le_sub_left hinv _
    _ = turanFactor G := rfl
end BN
