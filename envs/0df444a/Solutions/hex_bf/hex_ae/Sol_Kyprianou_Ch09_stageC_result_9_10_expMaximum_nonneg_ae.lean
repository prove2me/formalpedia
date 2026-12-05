-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_expMaximum_nonneg_ae
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T09:37:22.794052+00:00
-- url     : https://prove2.me/submissions/a6fe2fb9-817e-408b-80a6-2e71664e35a8

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F),
    ∀ᵐ pair ∂(P.prod ν), 0 ≤ Kyprianou.Ch09.B1.expMaximum X e pair := by
  intro Ω E _ _ P _ ν _ F X e hX
  apply Filter.Eventually.of_forall
  intro pair
  -- expMaximum is definitionally pathSupAt at the horizon `e pair.2`.
  show 0 ≤ Kyprianou.Ch09.B1.pathSupAt X (e pair.2) pair.1
  -- pathSupAt is definitionally the sSup of the path image over times ≤ T.
  show 0 ≤ sSup ((fun s : ℝ≥0 => X s pair.1) ''
    {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2})
  have h0 : X 0 pair.1 = 0 := congrFun hX.1.start_zero pair.1
  have hle : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ e pair.2 := by
    cases h : e pair.2 with
    | top => exact le_top
    | coe r => exact WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ r)
  have hmem : X 0 pair.1 ∈ (fun s : ℝ≥0 => X s pair.1) ''
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2} :=
    ⟨0, hle, rfl⟩
  by_cases hb : BddAbove ((fun s : ℝ≥0 => X s pair.1) ''
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2})
  · have h := le_csSup hb hmem
    rw [h0] at h
    exact h
  · rw [Real.sSup_of_not_bddAbove hb]
