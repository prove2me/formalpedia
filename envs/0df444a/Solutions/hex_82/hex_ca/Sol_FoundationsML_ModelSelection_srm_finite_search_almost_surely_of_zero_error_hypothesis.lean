-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_finite_search_almost_surely_of_zero_error_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:10:49.708195+00:00
-- url     : https://prove2.me/submissions/760fb08b-1aee-41b6-b186-d24e546a9edb

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability
import Theorems.hex_f5.hex_c4.Thm_FoundationsML_ModelSelection_srm_zero_empirical_error_truncation

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (h₀ : X → ℝ) (hh₀ : h₀ ∈ Hk k₀)
    (hA : MeasurableSet {x | h₀ x ≠ c x}) (hR : GeneralizationError D c h₀ = 0) :
    (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k, k₀ ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c h₀ + RademacherComplexity D (Hk k₀) m + Real.sqrt (Real.log k₀ / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log k / m)}).toReal = 1 := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hZ := (zero_empirical_error_probability D c h₀ hA m).1
  rw [hR, sub_zero, one_pow] at hZ
  have hsub : {S : Fin m → X | EmpiricalError S c h₀ = 0} ⊆
      {S : Fin m → X | ∀ k, k₀ ≤ k → ∀ h ∈ Hk k,
        EmpiricalError S c h₀ + RademacherComplexity D (Hk k₀) m + Real.sqrt (Real.log k₀ / m) ≤
          EmpiricalError S c h + RademacherComplexity D (Hk k) m +
            Real.sqrt (Real.log k / m)} := by
    intro S hS
    exact srm_zero_empirical_error_truncation D c Hk hHk hNested m hHk_sup S k₀ hk₀ h₀ hh₀ hS
  apply le_antisymm
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · rw [← hZ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
