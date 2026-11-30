-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.lintegral_exp_neg_norm_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:16.162426+00:00
-- url     : https://prove2.me/submissions/939d558d-9bd2-422d-8f8c-208bf61da71b

import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Definitions.hex_5b.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrA
import Theorems.hex_d0.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exp_neg_le_rpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-δ * ‖x‖)) ∂μ < ⊤ := by
  obtain ⟨C, hC, hb⟩ := exp_neg_le_rpow hδ (Module.finrank ℝ E + 1)
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-δ * ‖x‖)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal C *
          ENNReal.ofReal ((1 + ‖x‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hb _ (norm_nonneg _))
    _ = ENNReal.ofReal C *
          ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (μ := μ) (by push_cast; linarith))
end ReciprocityTheory.ChartRestriction.DS.S7
