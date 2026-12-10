-- Prove2me | solution 1 for Mata2024.Bridges.discountStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:36:18.821753+00:00
-- url     : https://prove2.me/submissions/3078fdab-27e8-452b-b39d-a5dcede92cd5

import Theorems.hex_31.hex_98.Thm_Mata2024_Bridges_discountTailIdentity
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a b : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ b)
    (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    (∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A) =
      ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (k t*D t)*ENNReal.ofReal (A t.toNNReal) := by
  dsimp only
  let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
  let Q (t : ℝ) := k t*D t
  let μ := volume.restrict (Ici (0:ℝ))
  have hki (s t : ℝ) : IntervalIntegrable k volume s t :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hmD : Measurable D := by
    exact Real.continuous_exp.measurable.comp
      ((intervalIntegral.continuous_primitive hki 0).neg.measurable)
  have hmQ : Measurable Q := hk.mul hmD
  obtain ⟨B,hB0,hBA,hEq⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hAm hA0 hAr
  have hBot : Tendsto B atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hB0 x hx).symm
  have hL : Function.leftLim B 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    have H : ∀ᶠ x in 𝓝[<] (0:ℝ), x ∈ Iio (0:ℝ) := self_mem_nhdsWithin
    exact H.mono (fun x hx => (hB0 x hx).symm)
  have hNeg : B.measure (Iio (0:ℝ)) = 0 := by rw [B.measure_Iio hBot,hL,sub_zero,ENNReal.ofReal_zero]
  let F (z : ℝ×ℝ) := if z.1 ≤ z.2 then ENNReal.ofReal (Q z.2) else 0
  have hmF : Measurable F := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (ENNReal.measurable_ofReal.comp (hmQ.comp measurable_snd)) measurable_const
  have hInner₁ (u : ℝ) (hu : 0 ≤ u) : (∫⁻ t, F (u,t) ∂μ) = ENNReal.ofReal (D u) := by
    have H := Mata2024.Bridges.discountTailIdentity k hk a b ha hkB u hu
    change IntegrableOn Q (Ioi u) ∧ (∫ t in Ioi u,Q t) = D u at H
    have hI : (∫⁻ t in Ici u, ENNReal.ofReal (Q t)) = ENNReal.ofReal (D u) := by
      rw [← restrict_Ioi_eq_restrict_Ici,← ofReal_integral_eq_lintegral_ofReal H.1, H.2]
      exact Eventually.of_forall (fun t => mul_nonneg (ha.le.trans (hkB t).1) (Real.exp_nonneg _))
    have ev : (∫⁻ t, F (u,t) ∂μ) = ∫⁻ t in Ici u, ENNReal.ofReal (Q t) := by
      change (∫⁻ t, (Ici u).indicator (fun t => ENNReal.ofReal (Q t)) t ∂μ) = _
      rw [lintegral_indicator measurableSet_Ici]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ici.mpr hu)]
    exact ev.trans hI
  have hInner₂ (t : ℝ) (ht : 0 ≤ t) : (∫⁻ u, F (u,t) ∂B.measure) =
      ENNReal.ofReal (Q t)*ENNReal.ofReal (A t.toNNReal) := by
    change (∫⁻ u, (Iic t).indicator (fun _ => ENNReal.ofReal (Q t)) u ∂B.measure) = _
    rw [lintegral_indicator measurableSet_Iic,lintegral_const,Measure.restrict_apply_univ, B.measure_Iic hBot,sub_zero]
    have he := hBA t.toNNReal
    rw [Real.coe_toNNReal _ ht] at he
    rw [he]
  rw [← hEq]
  calc
    (∫⁻ u, ENNReal.ofReal (D u) ∂B.measure) = ∫⁻ u, ∫⁻ t, F (u,t) ∂μ ∂B.measure := by
      apply lintegral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNeg] with u hu
      exact (hInner₁ u (le_of_not_gt hu)).symm
    _ = ∫⁻ t, ∫⁻ u, F (u,t) ∂B.measure ∂μ := by rw [lintegral_lintegral_swap (hmF.aemeasurable)]
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      exact hInner₂ t ht
