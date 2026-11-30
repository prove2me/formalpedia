-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_lintegral_lt_top_of_le_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:58.735228+00:00
-- url     : https://prove2.me/submissions/7c4ef6da-810d-4ae8-bf86-99d8f23bef60

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [T2Space M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (K : Set M) (hK : IsCompact K) (h : M → ℝ) (hh : Continuous h) (f : M → ℝ≥0∞)
    (hf : ∀ x, f x ≤ K.indicator (fun x => ENNReal.ofReal (h x)) x) : ∫⁻ x, f x ∂μ < ⊤ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hint : IntegrableOn h K μ := hh.continuousOn.integrableOn_compact hK
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, K.indicator (fun x => ENNReal.ofReal (h x)) x ∂μ := lintegral_mono hf
    _ = ∫⁻ x in K, ENNReal.ofReal (h x) ∂μ := lintegral_indicator hKm _
    _ < ⊤ := by
        first
          | exact hint.lintegral_lt_top
          | exact Integrable.lintegral_lt_top hint
end ReciprocityTheory.L2DbarEstimates.I
