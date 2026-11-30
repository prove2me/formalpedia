-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_strict_crossing_sum_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:36:10.081842+00:00
-- url     : https://prove2.me/submissions/d50df488-a139-4e72-858c-1a8542f2a11a

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : ℝ≥0) (N : ℕ)
    (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ i ∈ Finset.range N, u i < θ → θ < u (i+1) → |a i| ≤ K) :
    |∑ i ∈ Finset.range N, if u i < θ ∧ θ < u (i+1) then a i else 0| ≤ K := by 
  classical
  by_cases hex : ∃ i ∈ Finset.range N, u i < θ ∧ θ < u (i+1)
  · obtain ⟨i,hi,hcross⟩ := hex
    have huq : ∀ j : ℕ, j ≠ i → ¬ (u j < θ ∧ θ < u (j+1)) := by
      intro j hj h
      rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · exact (not_lt_of_ge (hu (Nat.succ_le_of_lt hjlt))) (hcross.1.trans h.2)
      · exact (not_lt_of_ge (hu (Nat.succ_le_of_lt hjgt))) (h.1.trans hcross.2)
    rw [Finset.sum_eq_single i]
    · simp only [if_pos hcross]
      exact hb i hi hcross.1 hcross.2
    · intro j hj hji
      exact if_neg (huq j hji)
    · exact fun hn => (hn hi).elim
  · have hz : ∀ i ∈ Finset.range N, (if u i < θ ∧ θ < u (i+1) then a i else 0) = 0 :=
      fun i hi => if_neg (fun h => hex ⟨i,hi,h⟩)
    rw [Finset.sum_eq_zero hz,abs_zero]
    exact hK
