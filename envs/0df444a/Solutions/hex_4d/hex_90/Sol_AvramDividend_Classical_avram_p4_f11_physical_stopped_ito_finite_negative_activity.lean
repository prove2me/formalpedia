-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_f11_physical_stopped_ito_finite_negative_activity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T09:41:55.409628+00:00
-- url     : https://prove2.me/submissions/b1e529fb-c583-4f0d-a3db-1ec3e5eef9fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_d4.hex_43.Thm_AvramDividend_Classical_avram_p4_f11_finite_activity_intrinsic_to_physical_first_exit_ito
import Theorems.hex_53.hex_5f.Thm_AvramDividend_Classical_avram_p4_f11_finite_activity_global_intrinsic_martingale_fields
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (hActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (hTop : C = ⊤) :
    ∀ (b : ℝ) (n : ℕ), 1 < b → 0 < n →
      let τ : Ω → ℝ≥0∞ := fun ω =>
        min (twoSidedExitUpTimeCorrected X (b - 1) ω)
          (min (twoSidedExitDownTimeCorrected X (-1) ω) (n : ℝ≥0∞))
      ∃ (R M : Ω → ℝ),
        Integrable R P ∧ Integrable M P ∧
        (∀ ω : Ω, R ω =
          (∫ s : ℝ in Icc (0 : ℝ) (n : ℝ),
            if ENNReal.ofReal s < τ ω ∧
              0 < 1 + X.X (Real.toNNReal s) ω ∧
              ENNReal.ofReal (1 + X.X (Real.toNNReal s) ω) < C then
              Real.exp (-(q * s)) *
                (X.generator w (1 + X.X (Real.toNNReal s) ω) -
                  q * w (1 + X.X (Real.toNNReal s) ω))
            else 0)) ∧
        (∫ ω, M ω ∂P) = 0 ∧
        (∀ᵐ ω ∂P,
          Real.exp (-(q * ENNReal.toReal (τ ω))) *
            w (1 + X.X (ENNReal.toNNReal (τ ω)) ω) ≤
          w 1 + M ω + R ω) := by
  obtain ⟨R, Jsmall, M, hRsrc, hJsrc, hRI, hJI, hRM, hJM, hDecomp⟩ :=
    AvramDividend.Classical.avram_p4_f11_finite_activity_global_intrinsic_martingale_fields X hX hActivity
  exact AvramDividend.Classical.avram_p4_f11_finite_activity_intrinsic_to_physical_first_exit_ito
    X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth
    hw_gen hw_grad hActivity
    ⟨R, Jsmall, M, hRsrc, hJsrc, hRI, hJI, hRM, hJM, hDecomp⟩ hTop
