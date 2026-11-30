-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_f_assembly_original_uniform_ceil_pair_lintegral_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-04T23:15:46.453294+00:00
-- url     : https://prove2.me/submissions/038fbfc2-06d3-4ba9-9475-acf50b802c2d

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_e5.hex_e6.Thm_AvramDividend_Classical_avram_wave7_06_original_negative_band_marked_times_finite
import Theorems.hex_3c.hex_3b.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_expected_ceil_pair_tendsto

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    let F : Ω → Finset ℝ≥0 := fun ω =>
      (avram_wave7_06_original_negative_band_marked_times_finite X ω T n).toFinset
    let A : ℕ → Ω → ℝ≥0∞ := fun k ω =>
      ((((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 =>
        Nat.ceil ((p.1 : ℝ) * (k : ℝ) / (T : ℝ)) <
          Nat.ceil ((p.2 : ℝ) * (k : ℝ) / (T : ℝ)))).card : ℕ) : ℝ≥0∞)
    let r : ℝ :=
      (((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((n : ℝ) + 1))))).toReal)
    Tendsto (fun k => ∫⁻ ω, A k ω ∂P) atTop
      (𝓝 (ENNReal.ofReal (r ^ 2 / 2))) := by
  exact avram_p4_f_assembly_original_expected_ceil_pair_tendsto X T hT n
