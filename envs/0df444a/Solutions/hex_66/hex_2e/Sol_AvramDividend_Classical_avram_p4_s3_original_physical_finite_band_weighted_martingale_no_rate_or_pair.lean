-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_s3_original_physical_finite_band_weighted_martingale_no_rate_or_pair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T10:35:40.844199+00:00
-- url     : https://prove2.me/submissions/f6a57f93-02d9-4210-afe3-18a829e6d92e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_23.hex_c5.Thm_AvramDividend_Classical_avram_p4_s3_original_physical_weighted_condExp_zero_meas_and_rate_auto
import Theorems.hex_96.hex_38.Thm_AvramDividend_Classical_avram_p4_s3_original_negative_borel_cell_centred_L2_from_full_band

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- The actual finite-band weighted compensated Lévy increment is a martingale step. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (n : ℕ)
    (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T)
    (ε : ℝ) (hε : 0 < ε) (B : Set ℝ)
    (hB : MeasurableSet B) (hBand : B ⊆ Ioo (-1 : ℝ) (-ε))
    (hCut : B ⊆ Iic (-(1 / ((n : ℝ) + 1))))
    (H : Ω → ℝ) (hH : StronglyMeasurable[𝓕 s] H)
    (hHL2 : MemLp H 2 P) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc s t ×ˢ B)
    let r : ℝ :=
      (((t - s : ℝ≥0) : ℝ≥0∞) * X.ν B).toReal
    P[(fun ω => H ω * ((N ω).toReal - r)) | 𝓕 s] =ᵐ[P] 0 := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc s t ×ˢ B)
  let r : ℝ := (((t - s : ℝ≥0) : ℝ≥0∞) * X.ν B).toReal
  change P[(fun ω => H ω * ((N ω).toReal - r)) | 𝓕 s] =ᵐ[P] 0
  have hCountL2 : MemLp (fun ω => (N ω).toReal - r) 2 P :=
    avram_p4_s3_original_negative_borel_cell_centred_L2_from_full_band
      X T n s t hst htT B hB hCut
  exact avram_p4_s3_original_physical_weighted_condExp_zero_meas_and_rate_auto
    X s t hst ε hε B hB hBand N rfl H hH hHL2 hCountL2
