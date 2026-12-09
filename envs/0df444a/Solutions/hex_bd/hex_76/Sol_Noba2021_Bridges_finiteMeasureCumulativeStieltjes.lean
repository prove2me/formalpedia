-- Prove2me | solution 1 for Noba2021.Bridges.finiteMeasureCumulativeStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:39.23732+00:00
-- url     : https://prove2.me/submissions/fa5118b9-46b3-4783-9980-a8a2537839c1

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ G : StieltjesFunction ℝ, (∀ t, G t=(μ (Iic t)).toReal) ∧ G.measure=μ := by
  by_cases h : μ=0
  · subst μ
    refine ⟨0,fun _ => ?_,?_⟩ <;> simp
  let c : ℝ≥0 := (μ univ).toNNReal
  let ν : Measure ℝ := (μ univ)⁻¹ • μ
  have hc : μ univ≠0 := by
    intro hz
    exact h (Measure.measure_univ_eq_zero.mp hz)
  have hc' : μ univ≠⊤ := measure_ne_top μ _
  have hce : (c:ℝ≥0∞)=μ univ := ENNReal.coe_toNNReal hc'
  haveI : IsProbabilityMeasure ν := ⟨by change (μ univ)⁻¹*μ univ=1; exact ENNReal.inv_mul_cancel hc hc'⟩
  have hμ : c • ν=μ := by
    change (c:ℝ≥0∞) • ((μ univ)⁻¹ • μ)=μ
    rw [hce,smul_smul,ENNReal.mul_inv_cancel hc hc',one_smul]
  refine ⟨c • cdf ν,fun t => ?_,?_⟩
  · have hh : μ (Iic t)=(c:ℝ≥0∞)*ν (Iic t) := by
      conv_lhs => rw [← hμ]
      rfl
    change (c:ℝ)*cdf ν t=(μ (Iic t)).toReal
    rw [hh,ENNReal.toReal_mul,ENNReal.coe_toReal,cdf_eq_real,measureReal_def]
  · rw [StieltjesFunction.measure_smul,measure_cdf,hμ]
