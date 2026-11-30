-- Prove2me | solution 4 for AvramDividend.Classical.unbounded_esscher_root_first_passage_scale_decay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-24T13:39:24.443399+00:00
-- url     : https://prove2.me/submissions/072d2571-dfd8-4293-9a45-ba6d6f61e132

import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_f9.hex_38.Thm_AvramDividend_Classical_chat01_unbounded_esscher_decay_of_stopped_scale_balance
import Theorems.hex_ae.hex_d5.Thm_AvramDividend_Classical_chat04_unbounded_two_sided_exit_stopped_scale_identity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q) :
    ∀ x y : ℝ, 0 < x → x ≤ y →
      W x ≤ Real.exp (-(φ * (y - x))) * W y := by
  apply chat01_unbounded_esscher_decay_of_stopped_scale_balance
    X q hq W hW hnbv φ hφ hroot
  intro a x ha hx0 hxa
  exact chat04_unbounded_two_sided_exit_stopped_scale_identity
    X q hq W hW hnbv a x ha hx0 hxa
