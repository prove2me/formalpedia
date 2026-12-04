-- Prove2me | solution 1 for shortKilledJumpCountRateIdentifiesIntensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:22:57.38615+00:00
-- url     : https://prove2.me/submissions/7eb0b6bb-a554-4fd3-b58d-8a0df92e9581

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

private theorem shortLocalTimeAverageSurvivalTendsToOneV1 (eta : ℝ) (he : 0 ≤ eta) :
    Tendsto (fun h : ℝ => ENNReal.ofReal (1/h) *
      (∫⁻ r in Ioc 0 h, ENNReal.ofReal (Real.exp (-eta*r)) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  let B (h : ℝ) := ENNReal.ofReal (1/h)
  let G (r : ℝ) := ENNReal.ofReal (Real.exp (-eta*r))
  have hLim : Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hCont : Continuous G := ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hT : Tendsto G (nhdsWithin 0 (Ioi (0:ℝ))) (𝓝 (G 0)) :=
      hCont.continuousAt.continuousWithinAt.tendsto
    simpa [G] using hT
  have hevent : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  change Tendsto (fun h => B h * (∫⁻ r in Ioc 0 h, G r ∂volume))
    (nhdsWithin 0 (Ioi 0)) (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLim tendsto_const_nhds
  · filter_upwards [hevent] with h hh
    have hp : 0 < h := hh
    have hUnit : B h * ((volume : Measure ℝ).restrict (Ioc 0 h)) univ = 1 := by
      simp only [B]
      rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one hp.le)]
      rw [one_div_mul_cancel hp.ne',ENNReal.ofReal_one]
    calc
      G h = B h * (G h * ((volume : Measure ℝ).restrict (Ioc 0 h)) univ) := by
        rw [mul_left_comm,hUnit,mul_one]
      _ = B h * ∫⁻ _ : ℝ in Ioc 0 h, G h ∂volume := by rw [lintegral_const]
      _ ≤ B h * ∫⁻ r : ℝ in Ioc 0 h, G r ∂volume := by
        have hL : (∫⁻ _ : ℝ in Ioc 0 h, G h ∂volume) ≤ ∫⁻ r : ℝ in Ioc 0 h, G r ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr he)))
        gcongr
  · filter_upwards [hevent] with h hh
    have hp : 0 < h := hh
    calc
      B h * (∫⁻ r in Ioc 0 h, G r ∂volume) ≤ B h * ∫⁻ _ : ℝ in Ioc 0 h, (1:ENNReal) ∂volume := by
        have hL : (∫⁻ r : ℝ in Ioc 0 h, G r ∂volume) ≤ ∫⁻ _ : ℝ in Ioc 0 h, (1:ENNReal) ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hr.1.le))
        gcongr
      _ = 1 := by
        simp only [B]
        rw [lintegral_one,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg zero_le_one hp.le)]
        rw [one_div_mul_cancel hp.ne',ENNReal.ofReal_one]

theorem solution
    (eta : ℝ) (he : 0 ≤ eta) (intensity : ENNReal) (expectedCount : ℝ → ENNReal)
    (hCounts : ∀ h : ℝ, 0 < h →
      expectedCount h = (∫⁻ r in Ioc 0 h,
        ENNReal.ofReal (Real.exp (-eta*r)) ∂volume) * intensity) :
    Tendsto (fun h : ℝ => ENNReal.ofReal (1/h) * expectedCount h)
      (nhdsWithin 0 (Ioi 0)) (𝓝 intensity) := by
  have ha := shortLocalTimeAverageSurvivalTendsToOneV1 eta he
  have hlim := ENNReal.Tendsto.mul ha (Or.inl one_ne_zero)
    (tendsto_const_nhds (x := intensity)) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
  exact (mul_assoc _ _ _).trans (congrArg (fun y => ENNReal.ofReal (1/h)*y) (hCounts h hh).symm)
