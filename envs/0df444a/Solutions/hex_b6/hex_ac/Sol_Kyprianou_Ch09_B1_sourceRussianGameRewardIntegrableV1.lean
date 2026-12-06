-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameRewardIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:25:04.184821+00:00
-- url     : https://prove2.me/submissions/30612d00-ab2f-4f8b-9aa8-3e1afe55b61e

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
import Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The shared uniform BV envelope applies equally to admissible infinite stops. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 ≤ q) (hx : 0 ≤ x) :
    ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P := by
  obtain ⟨B,hBi,hBd⟩ := sourceRussianBVIntegrableEnvelopeV1 P X ψ d S J q x hBV hq hq0
  intro τ hτ
  have hM := sourceRussianStoppedRewardAEMeasurableV1 P F X ψ d S J q x hX hBV hx τ hτ
  apply Integrable.mono' hBi hM.aestronglyMeasurable
  filter_upwards [hBd] with w hw
  have hg : 0 ≤ russianGain X q x τ w := by
    unfold russianGain
    split
    · rfl
    · exact Real.exp_nonneg _
  rw [Real.norm_of_nonneg hg]
  exact hw τ
