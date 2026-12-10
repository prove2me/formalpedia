-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.heavySet_card_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:50:23.981368+00:00
-- url     : https://prove2.me/submissions/53355fc8-e0ff-43e2-a0c5-14acab41d7a7

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (hη : 0 < η) : ((heavySet G η).card : ℝ) ≤ 2 / η := by
  have hsum : ∑ v, (G.degree v : ℝ) = 2 * (numEdges G : ℝ) := by
    have := G.sum_degrees_eq_twice_card_edges
    unfold numEdges
    exact_mod_cast this
  have hle : ∑ v ∈ heavySet G η, (G.degree v : ℝ) ≤ 2 * (numEdges G : ℝ) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hge : ((heavySet G η).card : ℝ) * (η * numEdges G) ≤ ∑ v ∈ heavySet G η, (G.degree v : ℝ) := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro v hv
    simp only [heavySet, Finset.mem_filter] at hv
    exact hv.2.le
  rw [le_div_iff₀ hη]
  rcases Nat.eq_zero_or_pos (numEdges G) with h0 | hpos
  · have : heavySet G η = ∅ := by
      ext v
      simp only [heavySet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hv
      have h1 : (G.degree v : ℝ) ≤ ∑ w, (G.degree w : ℝ) :=
        Finset.single_le_sum (f := fun w => (G.degree w : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ v)
      rw [hsum, h0] at h1
      simp [h0] at hv h1
      linarith
    simp [this]
  · have hp : (0:ℝ) < numEdges G := by exact_mod_cast hpos
    have : ((heavySet G η).card : ℝ) * η * numEdges G ≤ 2 * numEdges G := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hp
