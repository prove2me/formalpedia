-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.reweight_compact_measure_to_levy_measure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:50:47.192546+00:00
-- url     : https://prove2.me/submissions/c9793fe9-dbce-4347-8386-a1a009ec978e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem exp_weight_controls_small_and_large_jumps (x : ℝ) (hx : 0 ≤ x) :
    min 1 (x^2) ≤ 4*(1-Real.exp (-x))^2 := by
  let e := 1 - Real.exp (-x)
  have he : 0 ≤ e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have h1x : 0 < 1+x := by linarith
  have he' : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) h1x).mpr (by linarith [Real.add_one_le_exp x])
  have he'' : x/(1+x) ≤ e := by
    have hh : x/(1+x) = 1 - 1/(1+x) := by field_simp; ring
    rw [hh]
    exact sub_le_sub_left he' 1
  by_cases hx1 : x ≤ 1
  · have hh : x/2 ≤ x/(1+x) := div_le_div_of_nonneg_left hx h1x (by linarith)
    have h := pow_le_pow_left₀ (div_nonneg hx (by norm_num : (0:ℝ) ≤ 2)) (hh.trans he'') 2
    exact (min_le_right _ _).trans (by linarith)
  · have hh : (1:ℝ)/2 ≤ x/(1+x) := by
      apply (le_div_iff₀ h1x).mpr
      linarith
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (hh.trans he'') 2
    exact (min_le_left _ _).trans (by linarith)

theorem solution
    (μ : Measure Mass) [IsFiniteMeasure μ] :
    ∃ π : Measure Time, π {0} = 0 ∧
      (∫⁻ z : Time, min (1:Mass) ((z:Mass)^2) ∂π) < ⊤ ∧
      ∀ (g : Time → ℝ), Measurable g →
        (∫ z, g z ∂π) =
        ∫ z in Ioo (0:Mass) ⊤, ((1-Real.exp (-z.toReal))^2)⁻¹ * g z.toNNReal ∂μ := by
  let S := Ioo (0:Mass) ⊤
  let E := fun z : Mass => (1-Real.exp (-z.toReal))^2
  let D := fun z : Mass => Real.toNNReal (E z)⁻¹
  have hS : MeasurableSet S := measurableSet_Ioo
  have hE : Measurable E := ((ENNReal.measurable_toReal.neg.exp.const_sub 1).pow_const 2)
  have hD : Measurable D := continuous_real_toNNReal.measurable.comp hE.inv
  have hED (z : Mass) : (D z : ℝ) = (E z)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg _))
  have htD : Measurable (fun z => (D z : Mass)) := measurable_coe_nnreal_ennreal.comp hD
  let ν := (μ.restrict S).withDensity (fun z => (D z : Mass))
  let π := ν.map ENNReal.toNNReal
  have hNull : π {0} = 0 := by
    rw [Measure.map_apply ENNReal.measurable_toNNReal (measurableSet_singleton _),
      withDensity_apply _ ((measurableSet_singleton _).preimage ENNReal.measurable_toNNReal),
      Measure.restrict_restrict ((measurableSet_singleton _).preimage ENNReal.measurable_toNNReal)]
    have he : ENNReal.toNNReal ⁻¹' ({0}:Set Time) ∩ S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz,hzs⟩
      change z.toNNReal = 0 at hz
      have ht : z ≠ ⊤ := (show z < (⊤:Mass) from hzs.2).ne
      have hx : z ≠ 0 := (show (0:Mass) < z from hzs.1).ne'
      exact hx (by rw [← ENNReal.coe_toNNReal ht, hz, ENNReal.coe_zero])
    rw [he, setLIntegral_empty]
  let k := fun z : Time => min (1:Mass) ((z:Mass)^2)
  have hk : Measurable k := by unfold k; fun_prop
  have hK : (∫⁻ z, k z ∂π) < ⊤ := by
    rw [lintegral_map hk ENNReal.measurable_toNNReal]
    change (∫⁻ z, (k ∘ ENNReal.toNNReal) z ∂(μ.restrict S).withDensity (fun z => (D z : Mass))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul _ htD (hk.comp ENNReal.measurable_toNNReal)]
    refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (4:Mass)) hS ?_) ?_
    · intro z hz
      have hpos : 0 < z.toReal := ENNReal.toReal_pos hz.1.ne' hz.2.ne
      have hEp : 0 < E z := sq_pos_of_pos
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)))
      change (D z : Mass) * min 1 ((z.toNNReal : Mass)^2) ≤ 4
      rw [← ENNReal.coe_one, ← ENNReal.coe_pow, ← ENNReal.coe_min, ← ENNReal.coe_mul,
        ← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      rw [hED, ← div_eq_inv_mul]
      exact (div_le_iff₀ hEp).mpr (exp_weight_controls_small_and_large_jumps z.toReal hpos.le)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
  refine ⟨π, hNull, hK, fun g hg => ?_⟩
  rw [integral_map ENNReal.measurable_toNNReal.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hD]
  simp only [NNReal.smul_def, smul_eq_mul, Function.comp_def, hED, E]
  rfl
