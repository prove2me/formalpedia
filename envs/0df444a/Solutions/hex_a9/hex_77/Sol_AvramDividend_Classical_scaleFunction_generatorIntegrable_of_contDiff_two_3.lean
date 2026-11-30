-- Prove2me | solution 3 for AvramDividend.Classical.scaleFunction_generatorIntegrable_of_contDiff_two
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T20:49:53.238496+00:00
-- url     : https://prove2.me/submissions/700025cb-e9b1-473c-8a79-a1eee8a5a026

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_37.hex_01.Thm_AvramDividend_Classical_generatorIntegrable_of_min_sq_bound
import Theorems.hex_ba.hex_e3.Thm_AvramDividend_Classical_scaleFunction_generatorIntegrand_aestronglyMeasurable
import Theorems.hex_4c.hex_d1.Thm_AvramDividend_Classical_scaleFunction_generatorIntegrand_min_sq_bound_of_contDiff_two

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a x : ℝ) (hx : x ∈ Ioo 0 a)
    (hC2 : ContDiffOn ℝ 2 W (Ioo 0 a)) :
    X.GeneratorIntegrable W x := by
  obtain ⟨C, hC, hbound⟩ :=
    scaleFunction_generatorIntegrand_min_sq_bound_of_contDiff_two
      X q W hW a x hx hC2
  apply generatorIntegrable_of_min_sq_bound X W x C hC
  · exact scaleFunction_generatorIntegrand_aestronglyMeasurable X q W hW x
  · filter_upwards [MeasureTheory.self_mem_ae_restrict
        (μ := X.ν) measurableSet_Iio] with y hy
    exact hbound y hy
