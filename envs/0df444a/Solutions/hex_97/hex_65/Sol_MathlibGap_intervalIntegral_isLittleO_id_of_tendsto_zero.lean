-- Prove2me | solution 1 for MathlibGap.intervalIntegral_isLittleO_id_of_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T16:17:45.773651+00:00
-- url     : https://prove2.me/submissions/4b62c3f1-1daf-4fba-9953-1c5bf7d90951

import Mathlib

/-!
Cesàro for integrals: if `h → 0` at `+∞` and `h` is locally integrable, then
`∫_a^T h = o(T)`. Split the integral where `|h| ≤ ε/2`; the first piece is a constant.
-/

open MeasureTheory Filter Asymptotics Topology

namespace CesaroProof

lemma integral_isLittleO {h : ℝ → ℝ} (a : ℝ)
    (hint : ∀ T, IntervalIntegrable h volume a T) (hlim : Tendsto h atTop (𝓝 0)) :
    (fun T => ∫ t in a..T, h t) =o[atTop] (fun T : ℝ => T) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by positivity)
  set T₂ := max a T₁
  set C := |∫ t in a..T₂, h t|
  filter_upwards [eventually_ge_atTop T₂, eventually_ge_atTop (2 * C / ε + |T₂|),
    eventually_ge_atTop 0] with T hT hTC hT0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint T₂)
    ((hint T₂).symm.trans (hint T))]
  have hbound : ‖∫ t in T₂..T, h t‖ ≤ ε / 2 * |T - T₂| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    have := hT₁ t (le_trans (le_max_right _ _) ht.1.le)
    rw [dist_zero_right] at this
    exact this.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hT)] at hbound
  have hCε : ε / 2 * (2 * C / ε) = C := by field_simp
  have h1 : ε / 2 * (2 * C / ε + |T₂|) ≤ ε / 2 * T := mul_le_mul_of_nonneg_left hTC (by positivity)
  have h2 : 0 ≤ ε / 2 * (|T₂| + T₂) := mul_nonneg (by positivity) (by linarith [neg_abs_le T₂])
  calc |(∫ t in a..T₂, h t) + ∫ t in T₂..T, h t| ≤ C + |∫ t in T₂..T, h t| := abs_add_le _ _
    _ ≤ ε * T := by nlinarith

end CesaroProof

theorem solution {h : ℝ → ℝ} (a : ℝ)
    (hint : ∀ T, IntervalIntegrable h MeasureTheory.volume a T)
    (hlim : Filter.Tendsto h Filter.atTop (nhds 0)) :
    (fun T => ∫ t in a..T, h t) =o[Filter.atTop] (fun T : ℝ => T) :=
  CesaroProof.integral_isLittleO a hint hlim
