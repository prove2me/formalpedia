-- Prove2me | solution 9 for AvramDividend.Classical.scaleFunction_contDiff_one_of_unbounded_variation_nonpositive_q
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T08:00:20.776651+00:00
-- url     : https://prove2.me/submissions/821fd967-1515-4344-b12b-0dd7eafd007a

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_d1.hex_4a.Thm_AvramDividend_Classical_unbounded_scaleFunction_negative_q_impossible
import Theorems.hex_8a.hex_aa.Thm_AvramDividend_Classical_unbounded_scale_C1_zero_discount_core

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq0 : q ≤ 0) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  rcases lt_or_eq_of_le hq0 with hqneg | hqeq
  · exact False.elim
      (AvramDividend.Classical.unbounded_scaleFunction_negative_q_impossible
        X q hqneg W hW hnbv)
  · subst hqeq
    exact AvramDividend.Classical.unbounded_scale_C1_zero_discount_core
      X W hW hnbv
