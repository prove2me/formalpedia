-- Prove2me | solution 1 for Mata2024.Bridges.compoundPoissonCharacteristicSmallTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:58:36.275543+00:00
-- url     : https://prove2.me/submissions/1c5de123-c8f7-4512-a2b2-a7185a4ade49

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hmX : ∀ t,Measurable (X t)) (h : IsCompoundPoissonProcess P X) :
    ∃ B : ℝ, 0≤B ∧ ∀ (t : ℝ≥0) (ξ : ℝ),
      ‖charFun (P.map (X t)) ξ-1‖ ≤ B*(t:ℝ) := by
  have H (t : ℝ≥0) (ξ : ℝ) :
      ‖charFun (P.map (X t)) ξ-1‖ ≤ 2*(P {ω | X t ω ≠ 0}).toReal := by
    let f (z : ℝ) := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
    have hm : Measurable f := by fun_prop
    have hunit (z : ℝ) : ‖f z‖=1 := by
      unfold f
      rw [Complex.norm_exp]
      simp
    rw [charFun_apply_real]
    change ‖(∫ z,f z ∂P.map (X t))-1‖ ≤ _
    rw [integral_map (hmX t).aemeasurable hm.aestronglyMeasurable]
    have hI : Integrable (f ∘ X t) P := Integrable.of_bound
      (hm.comp (hmX t)).aestronglyMeasurable 1 (ae_of_all _ (fun ω => (hunit (X t ω)).le))
    have hM : MeasurableSet {ω | X t ω ≠ 0} := (measurableSet_eq_fun (hmX t) measurable_const).compl
    have hE (ω : Ω) : ‖f (X t ω)-1‖ ≤ ({ω | X t ω ≠ 0} : Set Ω).indicator (fun _ => (2:ℝ)) ω := by
      by_cases hz : X t ω=0
      · simp [f,hz,indicator_apply]
      · rw [indicator_of_mem hz]
        exact (norm_sub_le _ _).trans (by rw [hunit,norm_one]; norm_num)
    have hg : Integrable (({ω | X t ω ≠ 0}:Set Ω).indicator (fun _ => (2:ℝ))) P :=
      (integrable_const _).indicator hM
    have hi := hI.sub (integrable_const (1:ℂ))
    rw [← show (∫ _ : Ω, (1:ℂ) ∂P)=1 by simp,← integral_sub (f:=fun ω => f (X t ω)) hI (integrable_const (1:ℂ))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have H := integral_mono hi.norm hg hE
    rw [integral_indicator hM,setIntegral_const,smul_eq_mul,measureReal_def,mul_comm] at H
    exact H
  rcases h with hz | ⟨r,N,Y,hr,hmN,_,hp,hX,_,_,_,_,_⟩
  · refine ⟨0,le_rfl,fun t ξ => ?_⟩
    have hn : P {ω | X t ω ≠ 0}=0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hz.mono (fun ω hω h => h (hω t)))
    simpa only [hn,ENNReal.toReal_zero,mul_zero,zero_mul] using H t ξ
  · refine ⟨2*(r:ℝ),by positivity,fun t ξ => (H t ξ).trans ?_⟩
    have hN : P {ω | N t ω ≠ 0} ≤ (r*t:ℝ≥0∞) := by
      have hm : MeasurableSet {ω | N t ω = 0} :=
        measurableSet_eq_fun (hmN t) measurable_const
      have h := hp t 0
      rw [poissonMeasure_singleton] at h
      simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] at h
      change P ({ω | N t ω = 0}ᶜ) ≤ _
      rw [prob_compl_eq_one_sub hm,h]
      apply tsub_le_iff_right.mpr
      have hl : 1 ≤ (r:ℝ)*(t:ℝ)+Real.exp (-((r:ℝ)*(t:ℝ))) := by
        linarith [Real.add_one_le_exp (-((r:ℝ)*(t:ℝ)))]
      have ht := ENNReal.ofReal_le_ofReal hl
      rw [ENNReal.ofReal_add (mul_nonneg r.coe_nonneg t.coe_nonneg) (Real.exp_nonneg _)] at ht
      simpa [ENNReal.ofReal_mul r.coe_nonneg,ENNReal.ofReal_coe_nnreal] using ht
    have hY : P {ω | X t ω ≠ 0} ≤ P {ω | N t ω ≠ 0} := by
      apply measure_mono_ae
      filter_upwards [hX] with ω ho hω
      by_contra hn
      have h0 : N t ω=0 := by
        change ¬ N t ω ≠ 0 at hn
        exact not_not.mp hn
      exact hω (by simp [ho t,h0])
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (hY.trans hN)
    have ht' : (P {ω | X t ω ≠ 0}).toReal ≤ (r:ℝ)*(t:ℝ) :=
      by simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal] using ht
    linarith
