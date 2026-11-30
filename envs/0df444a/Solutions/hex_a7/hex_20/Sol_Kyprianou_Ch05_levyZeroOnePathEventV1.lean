-- Prove2me | solution 1 for Kyprianou.Ch05.levyZeroOnePathEventV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:19:12.550062+00:00
-- url     : https://prove2.me/submissions/d77d26ff-ad7a-4611-b4df-ee926caa878c

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Data.ENNReal.Operations
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A time-zero event represented by a measurable event of the whole
path has probability zero or one, by the time-zero restricted path law. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (C : Set (ℝ≥0 → ℝ)) (hC : MeasurableSet C)
    (he : ∀ᵐ w ∂P, w ∈ B ↔ (fun t => X t w) ∈ C) :
    P B = 0 ∨ P B = 1 := by
  let Y : Ω → ℝ≥0 → ℝ := fun w t => X t w
  have hY : AEMeasurable Y P :=
    Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  have hLaw : Measure.map Y (P.restrict B) = P B • Measure.map Y P := by
    have h := Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hF 0 B hB
    simpa [Y, hX.start_zero] using h
  have heq : P (Y ⁻¹' C) = P B := by
    apply measure_congr
    filter_upwards [he] with w hw using propext hw.symm
  have hEqR : (P.restrict B) (Y ⁻¹' C) = P B := by
    rw [Measure.restrict_apply' (F.le 0 _ hB)]
    have he' : P (Y ⁻¹' C ∩ B) = P B := by
      apply measure_congr
      filter_upwards [he] with w hw
      exact propext ⟨fun h => h.2, fun h => ⟨hw.mp h, h⟩⟩
    exact he'
  have hh := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ C) hLaw
  rw [Measure.map_apply_of_aemeasurable hY.restrict hC, hEqR,
    Measure.smul_apply, Measure.map_apply_of_aemeasurable hY hC, heq] at hh
  by_cases hz : P B = 0
  · exact Or.inl hz
  · right
    exact (ENNReal.mul_eq_left hz (measure_ne_top P B)).mp hh.symm
