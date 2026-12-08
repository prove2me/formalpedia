-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.finiteNegativeActivityBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:19:39.459502+00:00
-- url     : https://prove2.me/submissions/25fe462a-af56-4327-9506-2828560a6284

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0) (hfinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    L.BoundedVariation := by
  refine ⟨hσ, ?_⟩
  have hb : ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν ≤
      ∫⁻ _ in Ioo (-1 : ℝ) 0, (1 : ℝ≥0∞) ∂L.ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))] with y hy
    rw [abs_of_neg hy.2, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
  rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hb
  exact hb.trans_lt ((measure_mono (Ioo_subset_Iio_self : Ioo (-1 : ℝ) 0 ⊆ Iio 0)).trans_lt hfinite)
