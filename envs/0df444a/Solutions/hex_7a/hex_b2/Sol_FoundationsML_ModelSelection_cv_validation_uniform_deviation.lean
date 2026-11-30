-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_validation_uniform_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:10:05.951619+00:00
-- url     : https://prove2.me/submissions/3bd5b005-d1ee-4528-9db4-36a1491da829

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_eb.hex_c5.Thm_FoundationsML_ModelSelection_countable_family_two_sided_uniform
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (m m1 m2 : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m) (hm2pos : 0 < m2)
    (g : (Fin m1 → X) → ℕ → (X → ℝ))
    (hg : ∀ S1 k x, g S1 k x = 1 ∨ g S1 k x = -1) (hg_meas : ∀ S1 k, Measurable (g S1 k))
    (ε : ℝ) (hε : 0 < ε) :
    1 - 4 * Real.exp (-2 * (α * m) * ε ^ 2) ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          |GeneralizationError D c (g p.1 k) - EmpiricalError p.2 c (g p.1 k)| ≤
            ε + Real.sqrt (Real.log k / (α * m))}).toReal := by
  rw [← hm2]
  set δ := 4 * Real.exp (-2 * (m2 : ℝ) * ε ^ 2) with hδdef
  have hδ0 : 0 < δ := by positivity
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
  set E := {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          |GeneralizationError D c (g p.1 k) - EmpiricalError p.2 c (g p.1 k)| ≤
            ε + Real.sqrt (Real.log k / m2)}
  by_cases hδ1 : δ < 1
  swap
  · push_neg at hδ1; linarith [ENNReal.toReal_nonneg (a := μ E)]
  have hm2r : (0 : ℝ) < m2 := by exact_mod_cast hm2pos
  have hsq : Real.sqrt (Real.log (4 / δ) / (2 * m2)) = ε := by
    have : 4 / δ = Real.exp (2 * m2 * ε ^ 2) := by
      rw [hδdef, show -2 * (m2 : ℝ) * ε ^ 2 = -(2 * m2 * ε ^ 2) by ring, Real.exp_neg]
      field_simp
    rw [this, Real.log_exp, show 2 * (m2 : ℝ) * ε ^ 2 / (2 * m2) = ε ^ 2 by field_simp,
      Real.sqrt_sq hε.le]
  have hsec : ∀ S1 : Fin m1 → X,
      ENNReal.ofReal (1 - δ) ≤ (Measure.pi (fun _ : Fin m2 => D)) (Prod.mk S1 ⁻¹' E) := by
    intro S1
    have h := (countable_family_two_sided_uniform D c hc hc_meas (g S1) (hg S1) (hg_meas S1)
      m2 hm2pos δ hδ0 hδ1).2
    rw [hsq] at h
    have hfin : (Measure.pi (fun _ : Fin m2 => D)) (Prod.mk S1 ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine le_trans h (ENNReal.toReal_mono hfin (measure_mono ?_))
    intro S2 hS2 k hk
    have := hS2 k hk
    rw [abs_sub_comm]; linarith
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D))
    (Measure.pi (fun _ : Fin m2 => D)) E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
