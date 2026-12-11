-- Prove2me | solution 1 for Mata2024.Bridges.stoppedRegulatorDiscountDecompose
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:17.357497+00:00
-- url     : https://prove2.me/submissions/47417765-ac04-4499-9cd2-40c7d6873c94

import Theorems.hex_76.hex_53.Thm_Mata2024_Bridges_exponentialTailIntegral
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 < q) :
    ∃ B : StieltjesFunction ℝ, (∀ t : ℝ≥0, B t = A t) ∧ (∀ t < (0:ℝ), B t = 0) ∧
      (∀ a ≥ 0, (∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A) =
      (∫⁻ t in Ico (0:ℝ) a, ENNReal.ofReal (q*Real.exp (-q*t))*ENNReal.ofReal (A t.toNNReal)) +
      ENNReal.ofReal (Real.exp (-q*a))*ENNReal.ofReal (Function.leftLim B a)) := by
  obtain ⟨B,hB0,hBA,hEq⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm ha hc
  refine ⟨B,hBA,hB0,?_⟩
  have hBot : Tendsto B atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx using (hB0 x hx).symm
  have hL : Function.leftLim B 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    have H : ∀ᶠ x in 𝓝[<] (0:ℝ), x ∈ Iio (0:ℝ) := self_mem_nhdsWithin
    exact H.mono (fun x hx => (hB0 x hx).symm)
  have hNeg : B.measure (Iio (0:ℝ)) = 0 := by
    rw [B.measure_Iio hBot,hL,sub_zero,ENNReal.ofReal_zero]
  intro a ha'
  let ν := B.measure.restrict (Ico (0:ℝ) a)
  let μ := volume.restrict (Ici (0:ℝ))
  let Q (t : ℝ) := ENNReal.ofReal (q*Real.exp (-q*t))
  have hmQ : Measurable Q := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul q)
  let H (z : ℝ×ℝ) := if z.1 ≤ z.2 then Q z.2 else 0
  have hmH : Measurable H := (hmQ.comp measurable_snd).ite
    (measurableSet_le measurable_fst measurable_snd) measurable_const
  have h₁ (u : ℝ) (hu : 0 ≤ u) : (∫⁻ t,H (u,t) ∂μ) = ENNReal.ofReal (Real.exp (-q*u)) := by
    change (∫⁻ t,(Ici u).indicator Q t ∂μ) = _
    rw [lintegral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ici.mpr hu)]
    exact Mata2024.Bridges.exponentialTailIntegral q hq u
  have h₂ (t : ℝ) : (∫⁻ u,H (u,t) ∂ν) = Q t * ν (Iic t) := by
    change (∫⁻ u,(Iic t).indicator (fun _ => Q t) u ∂ν) = _
    rw [lintegral_indicator measurableSet_Iic,lintegral_const, Measure.restrict_apply_univ]
  have h₃ : B.measure.restrict (Ici (0:ℝ)) = B.measure := by
    apply Measure.restrict_eq_self_of_ae_mem
    have he := measure_eq_zero_iff_ae_notMem.mp hNeg
    exact he.mono (fun t ht => (show (0:ℝ) ≤ t from le_of_not_gt ht))
  have hν (t : ℝ) (ht : 0 ≤ t) :
      ν (Iic t) = if t < a then ENNReal.ofReal (A t.toNNReal)
        else ENNReal.ofReal (Function.leftLim B a) := by
    unfold ν
    rw [Measure.restrict_apply measurableSet_Iic]
    split_ifs with h
    · have he : Iic t ∩ Ico 0 a = Iic t ∩ Ici 0 := by
        ext u
        exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,z.1.trans_lt h⟩⟩
      rw [he,← Measure.restrict_apply measurableSet_Iic,h₃,B.measure_Iic hBot,sub_zero]
      have he := hBA t.toNNReal
      rw [Real.coe_toNNReal _ ht] at he
      rw [he]
    · have he : Iic t ∩ Ico 0 a = Iio a ∩ Ici 0 := by
        ext u
        exact ⟨fun z => ⟨z.2.2,z.2.1⟩,fun z => ⟨z.1.le.trans (le_of_not_gt h),z.2,z.1⟩⟩
      rw [he,← Measure.restrict_apply measurableSet_Iio,h₃,B.measure_Iio hBot,sub_zero]
  rw [← hEq]
  calc
    (∫⁻ u, ENNReal.ofReal (Real.exp (-q*u)) ∂ν) = ∫⁻ u, ∫⁻ t,H (u,t) ∂μ ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := B.measure) (measurableSet_Ico (a:=0) (b:=a))] with u hu
      exact (h₁ u hu.1).symm
    _ = ∫⁻ t, Q t * ν (Iic t) ∂μ := by rw [lintegral_lintegral_swap hmH.aemeasurable]; simp_rw [h₂]
    _ = _ := by
      rw [← lintegral_add_compl _ (measurableSet_Iio (a:=a))]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Iio,
        Measure.restrict_restrict (measurableSet_Iio (a:=a)).compl,compl_Iio]
      have hI : Iio a ∩ Ici 0 = Ico 0 a := by ext t; simp [and_comm]
      rw [hI,inter_eq_left.mpr (Ici_subset_Ici.mpr ha')]
      congr 1
      · apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        change Q t * ν (Iic t) = _
        rw [hν t ht.1,if_pos ht.2]
      · calc
          _ = ∫⁻ t in Ici a,Q t*ENNReal.ofReal (Function.leftLim B a) := by
            apply setLIntegral_congr_fun measurableSet_Ici
            intro t ht
            change Q t * ν (Iic t) = _
            rw [hν t (ha'.trans ht),if_neg (not_lt.mpr ht)]
          _ = _ := by
            rw [lintegral_mul_const _ hmQ,Mata2024.Bridges.exponentialTailIntegral q hq]
