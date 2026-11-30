-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Conv.fatou_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:09.090855+00:00
-- url     : https://prove2.me/submissions/f75d333e-3ff1-4a2a-9f6f-22af55a740f5

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conv
namespace GlobalTheory.CompanionTheory.Conv
theorem _root_.solution {α : Type} [MeasurableSpace α] {ν : Measure α} {g : ℕ → α → ℝ} {g0 : α → ℝ}
    {c : ℝ} (hi : ∀ k, Integrable (g k) ν) (hnn : ∀ k, ∀ᵐ y ∂ν, 0 ≤ g k y)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun k => g k y) atTop (𝓝 (g0 y)))
    (hc : ∀ k, ∫ y, g k y ∂ν ≤ c) :
    Integrable g0 ν ∧ ∫ y, g0 y ∂ν ≤ c := by
  have hm : AEStronglyMeasurable g0 ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).aestronglyMeasurable) hlim
  have hnn0 : ∀ᵐ y ∂ν, 0 ≤ g0 y := by
    filter_upwards [ae_all_iff.2 hnn, hlim] with y h1 h2
    exact ge_of_tendsto' h2 h1
  have hc0 : 0 ≤ c := (integral_nonneg_of_ae (hnn 0)).trans (hc 0)
  have hk : ∀ k, ∫⁻ y, ENNReal.ofReal (g k y) ∂ν ≤ ENNReal.ofReal c := fun k => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (hnn k)]
    exact ENNReal.ofReal_le_ofReal (hc k)
  have hle : ∫⁻ y, ENNReal.ofReal (g0 y) ∂ν ≤ ENNReal.ofReal c := by
    calc ∫⁻ y, ENNReal.ofReal (g0 y) ∂ν
        = ∫⁻ y, liminf (fun k => ENNReal.ofReal (g k y)) atTop ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with y hy
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hy).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ y, ENNReal.ofReal (g k y) ∂ν) atTop :=
          lintegral_liminf_le' (fun k => (hi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal c := liminf_le_of_frequently_le' (Frequently.of_forall hk)
  have hint : Integrable g0 ν :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn0).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  have := hle
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn0] at this
  exact (ENNReal.ofReal_le_ofReal_iff hc0).1 this
end GlobalTheory.CompanionTheory.Conv
