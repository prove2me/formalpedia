-- Prove2me | solution 2 for AvramDividend.Classical.unbounded_scale_C1_zero_discount_core
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-26T11:34:40.813979+00:00
-- url     : https://prove2.me/submissions/44186278-97e9-425f-94c9-a9677aaf3319

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.NormNum
import Theorems.hex_63.hex_6c.Thm_AvramDividend_Classical_unbounded_positive_discount_scale_exists_from_zero
import Theorems.hex_cf.hex_e6.Thm_AvramDividend_Classical_positive_esscher_root_of_unbounded_variation
import Theorems.hex_08.hex_83.Thm_AvramDividend_Classical_unbounded_tilted_scale_absolute_continuity
import Theorems.hex_04.hex_e9.Thm_AvramDividend_Classical_esscher_untilt_contDiffOn_one_of_tilt_contDiffOn_one
import Theorems.hex_e6.hex_c6.Thm_AvramDividend_Classical_unbounded_scale_C1_zero_iff_positive_discount

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- Pass from tilted positive-discount regularity to zero-discount C1. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (W : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by
  have hq : (0 : ℝ) < 1 := by norm_num
  obtain ⟨Wq, hWq⟩ :=
    unbounded_positive_discount_scale_exists_from_zero X hnbv W hW 1 hq
  obtain ⟨φ, hφ, hroot⟩ :=
    positive_esscher_root_of_unbounded_variation X hnbv 1 hq
  let V : ℝ → ℝ := fun x => Real.exp (-(φ * x)) * Wq x
  have hV : ∀ x : ℝ, 0 < x →
      V x = Real.exp (-(φ * x)) * Wq x := by
    intro x hx
    rfl
  have hVC1 : ContDiffOn ℝ 1 V (Ioi (0 : ℝ)) :=
    unbounded_tilted_scale_absolute_continuity
      X 1 hq Wq hWq hnbv φ hφ hroot V hV
  have hqC1 : ContDiffOn ℝ 1 Wq (Ioi (0 : ℝ)) :=
    esscher_untilt_contDiffOn_one_of_tilt_contDiffOn_one
      φ Wq V hVC1 hV
  exact (unbounded_scale_C1_zero_iff_positive_discount
    X hnbv W hW 1 hq Wq hWq).2 hqC1
