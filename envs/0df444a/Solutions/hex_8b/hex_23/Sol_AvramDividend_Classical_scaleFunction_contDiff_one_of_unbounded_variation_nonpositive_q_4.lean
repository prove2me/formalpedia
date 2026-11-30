-- Prove2me | solution 4 for AvramDividend.Classical.scaleFunction_contDiff_one_of_unbounded_variation_nonpositive_q
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T00:53:38.136797+00:00
-- url     : https://prove2.me/submissions/f75fbd26-6a1f-4b28-a3e1-75b257f4f343

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_d1.hex_4a.Thm_AvramDividend_Classical_unbounded_scaleFunction_negative_q_impossible
import Theorems.hex_8a.hex_aa.Thm_AvramDividend_Classical_unbounded_scale_C1_zero_discount_core
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq0 : q ≤ 0) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hneg
  · exact AvramDividend.Classical.unbounded_scale_C1_zero_discount_core
      X W hW hnbv
  · exact False.elim
      (AvramDividend.Classical.unbounded_scaleFunction_negative_q_impossible
        X q hneg W hW hnbv)
