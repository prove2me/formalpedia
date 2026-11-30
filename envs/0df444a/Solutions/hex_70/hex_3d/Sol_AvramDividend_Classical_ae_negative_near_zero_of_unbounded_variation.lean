-- Prove2me | solution 1 for AvramDividend.Classical.ae_negative_near_zero_of_unbounded_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T07:29:29.75803+00:00
-- url     : https://prove2.me/submissions/1de909d3-8954-4311-9d15-91a0393ed2d4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_45.hex_02.Thm_AvramDividend_Classical_ae_rogozin_negative_slopes_of_unbounded_variation
import Theorems.hex_b2.hex_e6.Thm_AvramDividend_Classical_ae_negative_near_zero_of_ae_rogozin_negative_slopes

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (hnbv : ¬ X.BoundedVariation) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      ∃ s : ℝ≥0, s < ε ∧ X.X s ω < 0 := by
  have hSlope : ∀ᵐ ω ∂P, ∀ C : ℝ,
      ∃ᶠ t in nhdsWithin (0 : ℝ≥0) (Ioi 0),
        X.X t ω < C * (t : ℝ) :=
    AvramDividend.Classical.ae_rogozin_negative_slopes_of_unbounded_variation X hnbv
  exact AvramDividend.Classical.ae_negative_near_zero_of_ae_rogozin_negative_slopes X hSlope
