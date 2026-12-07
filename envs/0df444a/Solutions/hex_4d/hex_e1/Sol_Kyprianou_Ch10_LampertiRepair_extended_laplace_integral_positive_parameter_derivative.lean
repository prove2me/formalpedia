-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.extended_laplace_integral_positive_parameter_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:39:26.719629+00:00
-- url     : https://prove2.me/submissions/3118fb63-71e5-428c-9c46-1071c4f306b3

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun a : ℝ => ∫ w, (expNegMass (Real.toNNReal a) (Z w)).toReal ∂P)
      (-(∫ w, (Z w).toReal * (expNegMass (Real.toNNReal q) (Z w)).toReal ∂P)) q := by
  let F (a : ℝ) (w : Ω) : ℝ :=
    if Z w = ⊤ then 0 else Real.exp (-(a * (Z w).toReal))
  let D (a : ℝ) (w : Ω) : ℝ := -(Z w).toReal * F a w
  have hm (a : ℝ) : Measurable (F a) :=
    Measurable.ite (hz (measurableSet_singleton (⊤ : Mass))) measurable_const
      (Real.continuous_exp.measurable.comp (hz.ennreal_toReal.const_mul a).neg)
  have he (a : ℝ) (ha : 0 ≤ a) (w : Ω) :
      F a w = (expNegMass (Real.toNNReal a) (Z w)).toReal := by
    by_cases h : Z w = ⊤
    · simp [F,expNegMass,h]
    · simp [F,expNegMass,h,Real.coe_toNNReal _ ha,Real.exp_nonneg]
  have hI : Integrable (F q) P := by
    refine Integrable.of_bound (hm q).aestronglyMeasurable 1 ?_
    filter_upwards with w
    by_cases h : Z w = ⊤
    · simp [F,h]
    simp only [F,h,if_false,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le ENNReal.toReal_nonneg))
  let d := q/2
  have hd : 0 < d := half_pos hq
  have hDer : HasDerivAt (fun a => ∫ w, F a w ∂P) (∫ w, D q w ∂P) q := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi d) (F' := D)
      (bound := fun _ => Real.exp (-1) / d) (Ioi_mem_nhds (half_lt_self hq))
      (Eventually.of_forall fun a => (hm a).aestronglyMeasurable) hI
      ((hz.ennreal_toReal.neg.mul (hm q)).aestronglyMeasurable) ?_ (integrable_const _) ?_).2
    · filter_upwards with w a ha
      by_cases h : Z w = ⊤
      · simpa [D,F,h] using (div_nonneg (Real.exp_nonneg (-1)) hd.le)
      let z := (Z w).toReal
      have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
      have hA : Real.exp (-(a*z)) ≤ Real.exp (-(d*z)) :=
        Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right ha.le hz0))
      simp only [D,F,h,if_false,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (Z w).toReal from hz0),
        abs_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_mul_of_nonneg_left hA hz0).trans ((le_div_iff₀ hd).mpr ?_)
      rw [show z * Real.exp (-(d*z)) * d = (d*z)*Real.exp (-(d*z)) by ring]
      exact Real.mul_exp_neg_le_exp_neg_one (d*z)
    · filter_upwards with w a ha
      by_cases h : Z w = ⊤
      · simpa [D,F,h] using (hasDerivAt_const a (0 : ℝ))
      have H := (((hasDerivAt_id a).mul_const (Z w).toReal).neg.exp)
      simp only [D,F,h,if_false]
      simpa only [one_mul,id_eq,Pi.neg_apply,mul_comm (-(Z w).toReal)] using H
  have hD : (∫ w, D q w ∂P) = -(∫ w, (Z w).toReal *
      (expNegMass (Real.toNNReal q) (Z w)).toReal ∂P) := by
    simp only [D,neg_mul,integral_neg,he q hq.le]
  rw [← hD]
  apply hDer.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with a ha
  exact integral_congr_ae (Eventually.of_forall fun w => (he a ha.le w).symm)
