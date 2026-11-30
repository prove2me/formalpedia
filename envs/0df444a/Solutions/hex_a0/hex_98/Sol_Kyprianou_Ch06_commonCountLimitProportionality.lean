-- Prove2me | solution 1 for Kyprianou.Ch06.commonCountLimitProportionality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:19:58.87318+00:00
-- url     : https://prove2.me/submissions/ed11bc45-64f9-4bf4-b487-6dc52b4eea00

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

/-- Limits of two deterministic rescalings of common counts are proportional,
with the ratio identified at a single nonzero reference observation. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (a b : ℕ → ℝ) (C D : ℕ → Omega → ℝ)
    (g h u v : Omega → ℝ)
    (hg : ∀ᵐ w ∂P, Tendsto (fun n => a n * C n w) atTop (nhds (g w)) ∧
      Tendsto (fun n => b n * C n w) atTop (nhds (h w)))
    (hu : ∀ᵐ w ∂P, Tendsto (fun n => a n * D n w) atTop (nhds (u w)) ∧
      Tendsto (fun n => b n * D n w) atTop (nhds (v w)))
    (hpos : 0 < P {w | 0 < g w})
    (hhn : ∀ᵐ w ∂P, 0 ≤ h w)
    (hmean : 0 < ∫ w, g w ∂P) :
    0 ≤ (∫ w, h w ∂P)/(∫ w, g w ∂P) ∧
      v =ᵐ[P] fun w => ((∫ x, h x ∂P)/(∫ x, g x ∂P)) * u w := by
  have hex : ∃ w, 0 < g w ∧ 0 ≤ h w ∧
      Tendsto (fun n => a n * C n w) atTop (nhds (g w)) ∧
      Tendsto (fun n => b n * C n w) atTop (nhds (h w)) := by
    by_contra! hn
    have hz : ∀ᵐ w ∂P, ¬ 0 < g w := by
      filter_upwards [hg,hhn] with w hw hh hp
      exact hn w hp hh hw.1 hw.2
    exact (ne_of_gt hpos) (by simpa using ae_iff.mp hz)
  obtain ⟨w0,hp,hh0,hg0,hh1⟩ := hex
  let c := h w0 / g w0
  have hc : 0 ≤ c := div_nonneg hh0 hp.le
  have hratio (K : ℕ → ℝ) (x y : ℝ)
      (hx : Tendsto (fun n => a n * K n) atTop (nhds x))
      (hy : Tendsto (fun n => b n * K n) atTop (nhds y)) :
      y = c*x := by
    have hL := hg0.mul hy
    have hR := hh1.mul hx
    have he : (fun n => (a n * C n w0)*(b n*K n)) =
        (fun n => (b n * C n w0)*(a n*K n)) := by
      funext n
      ring
    rw [he] at hL
    have heq := tendsto_nhds_unique hL hR
    dsimp [c]
    field_simp
    nlinarith
  have he : h =ᵐ[P] fun w => c*g w := by
    filter_upwards [hg] with w hw
    exact hratio (fun n => C n w) _ _ hw.1 hw.2
  have hcmean : (∫ w, h w ∂P) = c*(∫ w, g w ∂P) := by
    rw [integral_congr_ae he,integral_const_mul]
  have hc' : (∫ w, h w ∂P)/(∫ w, g w ∂P) = c := by
    rw [hcmean,mul_div_cancel_right₀ _ (ne_of_gt hmean)]
  rw [hc']
  refine ⟨hc,?_⟩
  filter_upwards [hu] with w hw
  exact hratio (fun n => D n w) _ _ hw.1 hw.2
