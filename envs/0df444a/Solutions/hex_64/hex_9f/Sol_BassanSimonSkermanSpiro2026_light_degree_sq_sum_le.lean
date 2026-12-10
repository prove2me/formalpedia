-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.light_degree_sq_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:53:40.071731+00:00
-- url     : https://prove2.me/submissions/03ea2967-88e5-41a1-8667-dc95374bbc74

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (hη : 0 < η) :
    ∑ v ∈ lightSet G η, ((G.degree v : ℝ)) ^ 2 ≤ 2 * η * (numEdges G : ℝ) ^ 2 := by
  have hsum : ∑ v, (G.degree v : ℝ) = 2 * (numEdges G : ℝ) := by
    have := G.sum_degrees_eq_twice_card_edges
    unfold numEdges
    exact_mod_cast this
  have hle : ∑ v ∈ lightSet G η, (G.degree v : ℝ) ≤ 2 * (numEdges G : ℝ) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have h1 : ∑ v ∈ lightSet G η, ((G.degree v : ℝ)) ^ 2 ≤ ∑ v ∈ lightSet G η, (η * numEdges G) * (G.degree v : ℝ) := by
    apply Finset.sum_le_sum
    intro v hv
    have : (G.degree v : ℝ) ≤ η * numEdges G := by
      simp only [lightSet, heavySet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact hv
    nlinarith [(by positivity : (0:ℝ) ≤ G.degree v)]
  rw [← Finset.mul_sum] at h1
  have hη' : 0 ≤ η * (numEdges G : ℝ) := by positivity
  calc _ ≤ _ := h1
    _ ≤ (η * numEdges G) * (2 * numEdges G) := mul_le_mul_of_nonneg_left hle hη'
    _ = _ := by ring
