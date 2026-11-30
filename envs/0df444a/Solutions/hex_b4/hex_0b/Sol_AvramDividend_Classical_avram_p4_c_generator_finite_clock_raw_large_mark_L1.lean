-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_c_generator_finite_clock_raw_large_mark_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T10:46:04.105519+00:00
-- url     : https://prove2.me/submissions/d985350c-10a6-446b-943e-579cd2b546a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_bd.hex_bc.Thm_AvramDividend_Classical_avram_p4_c_generator_finite_clock_large_mark_L1
import Theorems.hex_23.hex_f9.Thm_AvramDividend_Classical_avram_p4_c_generator_epsilon_large_jump_intensity_finite
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    {T : Type*} [mT : MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ]
    (R : T → ℝ) (hR : Measurable R)
    (w : ℝ → ℝ) (v ε : ℝ) (hv : 0 ≤ v) (hε : 0 < ε)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ t : ℝ, t < 0 → w t = 0)
    (hcap : ∀ t, R t ∈ Icc 0 v) :
    Integrable
      (fun p : T × ℝ => w (R p.1 + p.2) - w (R p.1))
      (μ.prod (X.ν.restrict (Iio (-ε)))) := by
  have htail : X.ν (Iio (-ε)) < ⊤ :=
    avram_p4_c_generator_epsilon_large_jump_intensity_finite X ε hε
  haveI : IsFiniteMeasure (X.ν.restrict (Iio (-ε))) :=
    (isFiniteMeasure_restrict).2 (ne_of_lt htail)
  have hcutI :=
    avram_p4_c_generator_finite_clock_large_mark_L1
      X μ R hR w v ε hv hε hw_cont hw_neg hcap
  have hcut : MeasurableSet {p : T × ℝ | p.2 < -ε} :=
    measurableSet_Iio.preimage measurable_snd
  have hcut_ae : ∀ᵐ p : T × ℝ
      ∂μ.prod (X.ν.restrict (Iio (-ε))), p.2 < -ε :=
    (Measure.ae_prod_iff_ae_ae hcut).2
      (Filter.Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Iio))
  apply hcutI.congr
  filter_upwards [hcut_ae] with p hp
  simp only [if_pos hp]