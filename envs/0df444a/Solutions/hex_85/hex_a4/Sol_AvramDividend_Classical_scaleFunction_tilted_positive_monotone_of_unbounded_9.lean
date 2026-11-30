-- Prove2me | solution 9 for AvramDividend.Classical.scaleFunction_tilted_positive_monotone_of_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-27T17:50:40.429468+00:00
-- url     : https://prove2.me/submissions/5c0e3aed-2050-45d4-a8c5-b0a27169a012

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_2d.hex_7a.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone_of_corrected_exit
import Theorems.hex_6d.hex_39.Thm_AvramDividend_Classical_unbounded_corrected_exit_scale_identity
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hbv : ¬ X.BoundedVariation) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧
      ∃ φ : ℝ, 0 < φ ∧
        MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) := by
  have hExit : ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      twoSidedExitExpectationCorrected X q a x =
        ENNReal.ofReal (W x / W a) := by
    intro a x ha hx hxa
    exact AvramDividend.Classical.unbounded_corrected_exit_scale_identity
      X q hq W hW hbv a x ha hx hxa
  exact AvramDividend.Classical.scaleFunction_tilted_positive_monotone_of_corrected_exit
    X hX q hq W hW hExit
