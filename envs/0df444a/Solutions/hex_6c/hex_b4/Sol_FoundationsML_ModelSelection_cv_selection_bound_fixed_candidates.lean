-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_selection_bound_fixed_candidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:33.682754+00:00
-- url     : https://prove2.me/submissions/4719637a-828c-4a16-b5af-c57ea9a6de1b

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_eb.hex_c5.Thm_FoundationsML_ModelSelection_countable_family_two_sided_uniform

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (g : ℕ → (X → ℝ)) (hg : ∀ k, ∀ x, g k x = 1 ∨ g k x = -1) (hg_meas : ∀ k, Measurable (g k))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (kCV : (Fin n → X) → ℕ)
    (hkCV : ∀ S, 1 ≤ kCV S ∧ ∀ k, 1 ≤ k → EmpiricalError S c (g (kCV S)) ≤ EmpiricalError S c (g k)) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin n => D) {S : Fin n → X | ∀ j : ℕ, 1 ≤ j →
        GeneralizationError D c (g (kCV S)) - GeneralizationError D c (g j) ≤
          2 * Real.sqrt (Real.log (max (kCV S) j) / n) +
            2 * Real.sqrt (Real.log (4 / δ) / (2 * n))}).toReal := by
  obtain ⟨hEm, hE⟩ := FoundationsML.ModelSelection.countable_family_two_sided_uniform D c hc hc_meas
    g hg hg_meas n hn δ hδ hδ1
  refine hE.trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro S hS
  simp only [Set.mem_setOf_eq] at hS ⊢
  intro j hj
  obtain ⟨hk1, hmin⟩ := hkCV S
  have hA := hS (kCV S) hk1
  have hB := hS j hj
  have hm := hmin j hj
  have hmono : ∀ k : ℕ, 1 ≤ k → k ≤ max (kCV S) j →
      Real.sqrt (Real.log k / n) ≤ Real.sqrt (Real.log (max (kCV S) j) / n) := by
    intro k hk hle
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (by exact_mod_cast hk)
    exact_mod_cast hle
  have h1 := hmono (kCV S) hk1 (le_max_left _ _)
  have h2 := hmono j hj (le_max_right _ _)
  rw [abs_le] at hA hB
  push_cast at h1 h2 ⊢
  linarith [hA.1, hA.2, hB.1, hB.2]
