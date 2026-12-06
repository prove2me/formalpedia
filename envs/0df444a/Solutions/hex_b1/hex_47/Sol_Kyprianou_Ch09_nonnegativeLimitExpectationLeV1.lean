-- Prove2me | solution 1 for Kyprianou.Ch09.nonnegativeLimitExpectationLeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:25:16.818311+00:00
-- url     : https://prove2.me/submissions/6a887baf-cadc-401d-bd6c-e15691aa5676

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n, 0 ≤ᵐ[P] f n)
    (hb : ∀ n, (∫ w, f n w ∂P) ≤ C)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g P ∧ (∫ w, g w ∂P) ≤ C := by
  have hg : 0 ≤ᵐ[P] g := by
    filter_upwards [hlim, ae_all_iff.mpr hn] with w hw hw'
    exact ge_of_tendsto hw (Eventually.of_forall hw')
  have hFatou := lintegral_liminf_le' (μ := P)
    (f := fun n w => ENNReal.ofReal (f n w)) (u := atTop)
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
  have he : (∫⁻ w, liminf (fun n => ENNReal.ofReal (f n w)) atTop ∂P) =
      ∫⁻ w, ENNReal.ofReal (g w) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hlim] with w hw
    exact (ENNReal.tendsto_ofReal hw).liminf_eq
  have hInt (n : ℕ) : (∫⁻ w, ENNReal.ofReal (f n w) ∂P) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hUp : (∫⁻ w, ENNReal.ofReal (g w) ∂P) ≤ ENNReal.ofReal C := by
    rw [he] at hFatou
    apply hFatou.trans
    simpa only [liminf_const] using liminf_le_liminf
      (Eventually.of_forall hInt : (fun n : ℕ => ∫⁻ w, ENNReal.ofReal (f n w) ∂P)
        ≤ᶠ[atTop] fun _ => ENNReal.ofReal C)
  have hgi : Integrable g P := ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hlim,
    (hasFiniteIntegral_iff_ofReal hg).mpr (hUp.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hg] at hUp
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hUp
