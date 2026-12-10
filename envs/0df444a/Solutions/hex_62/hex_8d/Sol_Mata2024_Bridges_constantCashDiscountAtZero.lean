-- Prove2me | solution 1 for Mata2024.Bridges.constantCashDiscountAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:58:31.14986+00:00
-- url     : https://prove2.me/submissions/3060cad8-f6ee-4a31-be74-ae174bff0377

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (q c : ℝ) (hc : 0≤c) :
    discountedIntegral q (fun _ : ℝ≥0 => c)=ENNReal.ofReal c := by
  obtain ⟨B,hneg,hB,hmeasure⟩ := Noba2021.Bridges.policyRegulatorStieltjes (fun _ : ℝ≥0 => c)
    (fun _ _ _ => le_rfl) hc (fun _ => continuousWithinAt_const)
  have h0 : B 0=c := by simpa only [NNReal.coe_zero] using hB 0
  have he (t : ℝ) (ht : 0≤t) : B t=c := by
    simpa only [Real.coe_toNNReal _ ht] using hB t.toNNReal
  have hn : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hneg t ht).symm))
  have hp : Tendsto B atTop (𝓝 c) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => (he t ht).symm))
  have hl : leftLim B 0=0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Iio 0)] with t ht
    exact (hneg t ht).symm
  have ha : B.measure (Iio (0:ℝ))=0 := by rw [B.measure_Iio hn,hl,sub_self,ENNReal.ofReal_zero]
  have hb : B.measure (Ioi (0:ℝ))=0 := by rw [B.measure_Ioi hp,h0,sub_self,ENNReal.ofReal_zero]
  have hNull : B.measure ({0}:Set ℝ)ᶜ=0 := by
    rw [← Iio_union_Ioi]
    exact measure_union_null ha hb
  have H : ∀ᵐ t ∂B.measure,t=0 := by
    have H := measure_eq_zero_iff_ae_notMem.mp hNull
    simpa only [mem_compl_iff,not_not,mem_singleton_iff] using H
  have huniv : B.measure univ=B.measure {0} := by
    apply measure_congr
    filter_upwards [H] with t ht
    apply propext
    change t∈(univ:Set ℝ) ↔ t∈({0}:Set ℝ)
    simp [ht]
  change (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure (fun _ : ℝ≥0 => c))=ENNReal.ofReal c
  have hg : ∀ᵐ t : ℝ ∂B.measure, ENNReal.ofReal (Real.exp (-q*t))=1 :=
    H.mono (fun t ht => by rw [ht,mul_zero,Real.exp_zero,ENNReal.ofReal_one])
  rw [← hmeasure,lintegral_congr_ae hg,lintegral_const,one_mul,huniv,B.measure_singleton,hl,h0,sub_zero]
