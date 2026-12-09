-- Prove2me | solution 1 for Noba2021.Bridges.cashCumulativeLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:14.402099+00:00
-- url     : https://prove2.me/submissions/ce6187b0-e41a-4a8f-82e0-be59ba80e95c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 < q) :
    discountedIntegral q A =
      ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal (q*Real.exp (-q*u)) *
        ENNReal.ofReal (A u.toNNReal) ∂volume := by
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  let w (u : ℝ) := ENNReal.ofReal (q*Real.exp (-q*u))
  let G (t u : ℝ) := if t ≤ u then w u else 0
  have hg : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G w
    have H : Measurable (fun u : ℝ × ℝ => ENNReal.ofReal (q*Real.exp (-q*u.2))) := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) H measurable_const
  have htime (t : ℝ) : (∫⁻ u, G t u ∂volume) = ENNReal.ofReal (Real.exp (-q*t)) := by
    have ht (u : ℝ) : G t u = (Ici t).indicator w u := by
      classical
      by_cases h : t ≤ u <;> simp [G,h,Set.indicator_of_mem,Set.indicator_of_notMem]
    simp_rw [ht]
    rw [lintegral_indicator measurableSet_Ici,← restrict_Ioi_eq_restrict_Ici]
    have hi : IntegrableOn (fun u : ℝ => q*Real.exp (-q*u)) (Ioi t) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) t).const_mul _
    change (∫⁻ u in Ioi t, ENNReal.ofReal (q*Real.exp (-q*u)) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun u => mul_nonneg hq.le (Real.exp_pos _).le)),
      integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    congr 1
    field_simp [hq.ne']
  have hcash (u : ℝ) : (∫⁻ t, G t u ∂B.measure) = w u*ENNReal.ofReal (B u) := by
    have ht (t : ℝ) : G t u = (Iic u).indicator (fun _ => w u) t := by
      classical
      by_cases h : t ≤ u <;> simp [G,h,Set.indicator_of_mem,Set.indicator_of_notMem]
    simp_rw [ht]
    rw [lintegral_indicator measurableSet_Iic,lintegral_const, Measure.restrict_apply_univ,
      B.measure_Iic hlim,sub_zero]
  change (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure A) = _
  rw [← hμ]
  simp_rw [← htime]
  rw [lintegral_lintegral_swap (μ:= B.measure) (ν:=volume) hg.aemeasurable]
  simp_rw [hcash]
  rw [← lintegral_add_compl _ measurableSet_Ici,compl_Ici]
  have hneg : (∫⁻ u in Iio (0:ℝ), w u*ENNReal.ofReal (B u) ∂volume) = 0 := by
    calc
      _ = ∫⁻ _ in Iio (0:ℝ), (0:ℝ≥0∞) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
        simp [hB0 u hu]
      _ = _ := lintegral_zero
  rw [hneg,add_zero]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro u hu
  have hh := hBA u.toNNReal
  rw [Real.coe_toNNReal u hu] at hh
  change w u * ENNReal.ofReal (B u) = w u*ENNReal.ofReal (A u.toNNReal)
  rw [hh]
