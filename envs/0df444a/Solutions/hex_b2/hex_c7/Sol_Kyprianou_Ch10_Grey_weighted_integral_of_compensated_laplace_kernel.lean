-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.weighted_integral_of_compensated_laplace_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:50:08.927093+00:00
-- url     : https://prove2.me/submissions/7ff7a571-fb4f-4306-afa0-c3354157a0c4

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem extended_real_laplace_integrable (μ : Measure Mass) [IsFiniteMeasure μ] (q : Time) :
    Integrable (fun z => (expNegMass q z).toReal) μ := by
  have hm : Measurable (fun z => (expNegMass q z).toReal) := by
    refine ENNReal.measurable_toReal.comp ?_
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  unfold expNegMass
  split
  · simp
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)

theorem solution
    (μ : Measure Mass) [IsFiniteMeasure μ] (c : Mass) (q : Time) :
    let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
    let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
    let G := fun z : Mass =>
      if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
    let L := fun a : Time => ∫ z, E a z ∂μ
    (∫ z, G z ∂(c • μ.withDensity fun w => (W w : Mass))) =
      c.toReal * (L q - L 0 + (q:ℝ)*(L 0 - L 1)) := by
  dsimp only
  let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
  let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
  let G := fun z : Mass =>
    if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
      (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
        (1-Real.exp (-z.toReal))^2
  have hm (a : Time) : Measurable (E a) := by
    apply ENNReal.measurable_toReal.comp
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hW : Measurable W := continuous_real_toNNReal.measurable.comp (((hm 0).sub (hm 1)).pow_const 2)
  have he (z : Mass) : (W z : ℝ) * G z = E q z - E 0 z + (q:ℝ)*(E 0 z - E 1 z) := by
    by_cases hz : z = 0
    · simp [G, E, W, hz, expNegMass]
    by_cases ht : z = ⊤
    · simp [G, E, W, ht, expNegMass]
    have hpos : 0 < z.toReal := ENNReal.toReal_pos hz ht
    have hN : 1 - Real.exp (-z.toReal) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)).ne'
    simp only [W, Real.coe_toNNReal _ (sq_nonneg _), E, G, expNegMass, hz, ht, if_false,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, NNReal.coe_zero, NNReal.coe_one, zero_mul,
      neg_zero, Real.exp_zero, one_mul]
    simp only [ENNReal.ofReal_one, ENNReal.toReal_one]
    field_simp [hN] <;> ring
  change (∫ z, G z ∂(c • μ.withDensity fun w => (W w : Mass))) = _
  rw [integral_smul_measure, integral_withDensity_eq_integral_smul hW]
  simp only [smul_eq_mul, NNReal.smul_def]
  congr 1
  have hI : ∀ a : Time, Integrable (E a) μ := extended_real_laplace_integrable μ
  rw [show (fun z => (W z : ℝ)*G z) = fun z =>
    E q z - E 0 z + (q:ℝ)*(E 0 z - E 1 z) from funext he]
  have hh := integral_add (f := fun z => E q z - E 0 z)
    (g := fun z => (q:ℝ)*(E 0 z - E 1 z))
    ((hI q).sub (hI 0)) (((hI 0).sub (hI 1)).const_mul (q:ℝ))
  rw [hh, integral_const_mul,
    integral_sub (f := E q) (g := E 0) (hI q) (hI 0),
    integral_sub (f := E 0) (g := E 1) (hI 0) (hI 1)]
