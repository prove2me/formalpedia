-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.integral_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:29.091018+00:00
-- url     : https://prove2.me/submissions/bcb348d5-7671-40aa-a147-2f7000e1599e

import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution {X : Type} [MeasurableSpace X] {μ₁ μ₂ : Measure X} {f : X → ℂ} (hf : Measurable f)
    (h : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (f x) ∂μ₁ = ∫⁻ x, ψ (f x) ∂μ₂) : ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  have e : μ₁.map f = μ₂.map f := by
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) hf,
      lintegral_map (measurable_one.indicator hs) hf, h _ (measurable_one.indicator hs)]
  have k : ∀ μ : Measure X, ∫ x, f x ∂μ = ∫ z, z ∂(μ.map f) := fun μ =>
    (integral_map hf.aemeasurable aestronglyMeasurable_id).symm
  rw [k, k, e]
end PositivityTheory.ThKCT.Unf
