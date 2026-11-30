-- Prove2me | solution 2 for AvramDividend.Classical.scaleFunction_contDiff_one_of_unbounded_variation_nonpositive_q
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T23:56:40.559436+00:00
-- url     : https://prove2.me/submissions/7f403220-7ad1-4dc8-8d7f-91ea8c13bb67

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_d1.hex_4a.Thm_AvramDividend_Classical_unbounded_scaleFunction_negative_q_impossible
import Theorems.hex_8a.hex_aa.Thm_AvramDividend_Classical_unbounded_scale_C1_zero_discount_core

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq0 : q ≤ 0) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  by_cases hq : q = 0
  · subst hq
    exact unbounded_scale_C1_zero_discount_core X W hW hnbv
  · have hlt : q < 0 := lt_of_le_of_ne hq0 hq
    exact False.elim
      (unbounded_scaleFunction_negative_q_impossible X q hlt W hW hnbv)
