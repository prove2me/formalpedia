-- Prove2me | solution 1 for AvramDividend.BailOut.scale_basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:25:34.701827+00:00
-- url     : https://prove2.me/submissions/5468fa1d-c46b-4a31-9158-2cf8084dd489

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_8d.hex_72.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone
import Theorems.hex_40.hex_52.Thm_AvramDividend_Classical_scaleDeriv_pos
import Theorems.hex_92.hex_e7.Thm_AvramDividend_Classical_scaleDeriv_continuous
import Theorems.hex_95.hex_61.Thm_AvramDividend_Classical_avram_wave3_02_pointwise_ratio_real_mono

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧ (∀ x : ℝ, 0 < x → 0 < deriv W x) ∧
      (∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x) ∧
      ContinuousOn (deriv W) (Set.Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) := by
  obtain ⟨L, -, -, -, -, -, -, -, hSt, -, -, -, hSc⟩ := AvramDividend.BailOut.classical_bridge Lv
  have hLs := hSt hL
  have hLW := hSc q W hq.le hW
  have hd := AvramDividend.Classical.scaleDeriv_pos L hLs q hq W hLW
  refine ⟨(AvramDividend.Classical.scaleFunction_tilted_positive_monotone L hLs q hq W hLW).1, hd,
    fun x hx => differentiableAt_of_deriv_ne_zero (hd x hx).ne',
    AvramDividend.Classical.scaleDeriv_continuous L hLs q hq W hLW, ?_⟩
  intro a b ha hab
  exact AvramDividend.Classical.avram_wave3_02_pointwise_ratio_real_mono L hLs q hq W hLW a b ha
    (ha.trans_le hab) hab (differentiableAt_of_deriv_ne_zero (hd a ha).ne')
    (differentiableAt_of_deriv_ne_zero (hd b (ha.trans_le hab)).ne')
