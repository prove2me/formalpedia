-- Prove2me | solution 1 for ListReplicableBias.LowerBound.explicit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:44:30.95452+00:00
-- url     : https://prove2.me/submissions/cbe27ad9-8edb-4523-b83a-a4e17fe83580

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_50.hex_d1.Thm_ListReplicableBias_LowerBound_lemma_5_10

noncomputable section

open MeasureTheory
open scoped ENNReal

open ListReplicableBias.LowerBound in
theorem solution {d N : ℕ} (A : SamplingAlgorithm d N) (ε δ : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hd : 20 * Real.log (2 * ((d : ℝ) + 1)) ≤ (d : ℝ))
    (hA : IsListReplicable A (d + 1) ε δ) :
    (3 / 12800 : ℝ) * (d : ℝ) ^ 2 /
      (ε ^ 2 * Real.log (2 * ((d : ℝ) + 1))) ≤ (N : ℝ) := by
  set ℓ := Real.log (2 * ((d : ℝ) + 1)) with hℓ
  have hε0 : 0 < ε := hε.1
  have hℓ0 : 0 < ℓ := Real.log_pos (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hd0 : (0 : ℝ) < d := by linarith
  set r := 40 * ε * ℓ / d with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ≤ 2 * ε := by
    rw [hr, div_le_iff₀ hd0]; nlinarith
  have key := lemma_5_10 A ε δ r hε hδ hA ⟨hr0, hr2⟩
  have e1 : (d : ℝ) * r / (10 * ε) = 4 * ℓ := by
    rw [hr]; field_simp; ring
  rw [e1] at key
  have e2 : r ^ 2 = 1600 * ε ^ 2 * ℓ ^ 2 / (d : ℝ) ^ 2 := by rw [hr]; field_simp; ring
  rw [e2] at key
  have key2 : 2 * ℓ * (d : ℝ) ^ 2 ≤ (16 / 3) * (N : ℝ) * (1600 * ε ^ 2 * ℓ ^ 2) := by
    have h := key
    have hdd : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have : (16 / 3 : ℝ) * (N : ℝ) * (1600 * ε ^ 2 * ℓ ^ 2 / (d : ℝ) ^ 2)
        = (16 / 3) * (N : ℝ) * (1600 * ε ^ 2 * ℓ ^ 2) / (d : ℝ) ^ 2 := by ring
    rw [this, le_div_iff₀ hdd] at h
    nlinarith
  have key3 : 3 * (d : ℝ) ^ 2 ≤ 12800 * (N : ℝ) * ε ^ 2 * ℓ := by
    have : ℓ * (2 * (d : ℝ) ^ 2) ≤ ℓ * ((25600 / 3) * (N : ℝ) * ε ^ 2 * ℓ) := by nlinarith
    have := le_of_mul_le_mul_left this hℓ0
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith
