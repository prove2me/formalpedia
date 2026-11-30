-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPosExt.est
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:43.566361+00:00
-- url     : https://prove2.me/submissions/d4d26b7e-ddfe-4767-a912-46bf4c42bde7

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_a7.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
namespace PositivityTheory.Rg.Rsw.L.LPosExt
theorem _root_.solution {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {G h : X → ℂ}
    (hG : Integrable G μ) (hh : Integrable h μ) {C : ℝ} (hoff : ∀ x ∉ K, G x - h x = 0)
    (hon : ∀ x ∈ K, ‖G x - h x‖ ≤ C) : ‖∫ x, G x ∂μ - ∫ x, h x ∂μ‖ ≤ C * μ.real K := by
  rw [← integral_sub hG hh, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => hoff x hx)]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hon
end PositivityTheory.Rg.Rsw.L.LPosExt
