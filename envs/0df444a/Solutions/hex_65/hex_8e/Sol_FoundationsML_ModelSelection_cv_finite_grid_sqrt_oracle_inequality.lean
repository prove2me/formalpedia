-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_finite_grid_sqrt_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:43.967163+00:00
-- url     : https://prove2.me/submissions/c4f593cf-7773-4120-898b-e5d976870f5d

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_bd.hex_aa.Thm_FoundationsML_ModelSelection_holdout_selection_sqrt_oracle_inequality
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (k : Fin K) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤ GeneralizationError D c (g p.1 k) +
            4 * Real.sqrt (3 * GeneralizationError D c (g p.1 k) * Real.log (2 * K / δ) / m2) +
            8 * Real.log (2 * K / δ) / m2}).toReal := by
  set ν := Measure.pi (fun _ : Fin m2 => D) with hν
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) ν with hμ
  set E := {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤ GeneralizationError D c (g p.1 k) +
            4 * Real.sqrt (3 * GeneralizationError D c (g p.1 k) * Real.log (2 * K / δ) / m2) +
            8 * Real.log (2 * K / δ) / m2} with hE
  have hsec : ∀ S1 : Fin m1 → X, ENNReal.ofReal (1 - δ) ≤ ν (Prod.mk S1 ⁻¹' E) := by
    intro S1
    have h := holdout_selection_sqrt_oracle_inequality D c K (g S1) (hA S1) m2 hm2
      (kcv S1) (hsel S1) k δ hδ0
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact h
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D)) ν E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
