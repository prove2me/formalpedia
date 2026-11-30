-- Prove2me | solution 1 for AvramDividend.Classical.avram_p2_c_borel_original_all_negative_from_rational_below_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T15:36:26.46109+00:00
-- url     : https://prove2.me/submissions/89d5099d-aa1d-4f42-b5ee-e748f8e17e13

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_68.hex_ac.Thm_AvramDividend_Classical_avram_p2_c_borel_original_separated_rate_from_below_cutoff_tests
import Theorems.hex_67.hex_93.Thm_AvramDividend_Classical_avram_p2_c_borel_harmonic_negative_band_exhaustion
import Theorems.hex_42.hex_39.Thm_AvramDividend_Classical_avram_wave7_01_source_borel_rate_from_separated_monotone_bands

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- Original negative Borel rate from harmonic cutoff totals and rational lower-halfline tests. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t)
    (B : Set ℝ) (hB : MeasurableSet B) (hBneg : B ⊆ Iio (0 : ℝ))
    (hCut : ∀ n : ℕ,
      (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc s t ×ˢ Iic (-(1 / ((n : ℝ) + 1)))) ∂P) =
        (((t - s : ℝ≥0) : ℝ≥0∞) * X.ν (Iic (-(1 / ((n : ℝ) + 1))))))
    (hBelow : ∀ (n : ℕ) (q : ℚ), (q : ℝ) < -(1 / ((n : ℝ) + 1)) →
      (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc s t ×ˢ Iic (q : ℝ)) ∂P) =
        (((t - s : ℝ≥0) : ℝ≥0∞) * X.ν (Iic (q : ℝ)))) :
    (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc s t ×ˢ B) ∂P) = (((t - s : ℝ≥0) : ℝ≥0∞) * X.ν B) := by
  obtain ⟨hBm, hBmono, hCover, hSep⟩ :=
    avram_p2_c_borel_harmonic_negative_band_exhaustion B hB hBneg
  apply avram_wave7_01_source_borel_rate_from_separated_monotone_bands
    X s t hst B
    (fun n => B ∩ Iic (-(1 / ((n : ℝ) + 1))))
    hBm hBmono hCover hSep
  intro n
  have hnPos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  apply avram_p2_c_borel_original_separated_rate_from_below_cutoff_tests
    X s t hst (1 / ((n : ℝ) + 1)) hnPos
    (B ∩ Iic (-(1 / ((n : ℝ) + 1))))
    (hB.inter measurableSet_Iic) inter_subset_right
    (Set.range (fun q : ℚ => (q : ℝ))) Rat.denseRange_cast (hCut n)
  intro a ha hac
  obtain ⟨q, rfl⟩ := ha
  exact hBelow n q hac
