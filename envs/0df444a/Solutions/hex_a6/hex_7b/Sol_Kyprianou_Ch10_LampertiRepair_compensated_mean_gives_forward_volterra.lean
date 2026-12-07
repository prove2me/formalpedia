-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_mean_gives_forward_volterra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:42:20.145967+00:00
-- url     : https://prove2.me/submissions/e8208775-4028-4870-aeed-fd06a295cb14

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (u q : Time) (hq : 0 < (q : ℝ)) (ψ x : ℝ)
    (hMean : (∫ w, (expNegMass q (Y u w)).toReal - ψ *
      (∫ s in Ioc (0 : ℝ) (u : ℝ), (Y (Real.toNNReal s) w).toReal *
        (expNegMass q (Y (Real.toNNReal s) w)).toReal) ∂P) =
      Real.exp (-((q : ℝ)*x))) :
    (∫ w, (expNegMass q (Y u w)).toReal ∂P) =
      Real.exp (-((q : ℝ)*x)) + ψ *
        (∫ s in Ioc (0 : ℝ) (u : ℝ), ∫ w, (Y (Real.toNNReal s) w).toReal *
          (expNegMass q (Y (Real.toNNReal s) w)).toReal ∂P) := by
  let L (z : Mass) := (expNegMass q z).toReal
  let J (z : Mass) := z.toReal * L z
  let V := (volume : Measure ℝ).restrict (Ioc 0 (u : ℝ))
  have hL : Measurable L := by
    exact (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (ENNReal.measurable_toReal.const_mul (q : ℝ)).neg))).ennreal_toReal
  have hJ : Measurable J := ENNReal.measurable_toReal.mul hL
  have hLB (z : Mass) : ‖L z‖ ≤ 1 := by
    by_cases hz : z = ⊤
    · simp [L,hz,expNegMass]
    rw [Real.norm_of_nonneg (show 0 ≤ L z from ENNReal.toReal_nonneg)]
    simp only [L,expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le ENNReal.toReal_nonneg))
  have hJB (z : Mass) : ‖J z‖ ≤ (q : ℝ)⁻¹ := by
    by_cases hz : z = ⊤
    · simp [J,L,hz,expNegMass,inv_nonneg.mpr hq.le]
    change ‖z.toReal * L z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    simp only [L,expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    let v := (q : ℝ)*z.toReal
    have hv : v ≤ Real.exp v :=
      (le_add_of_nonneg_right (zero_le_one' ℝ)).trans (Real.add_one_le_exp v)
    have H := mul_le_mul_of_nonneg_right hv (Real.exp_nonneg (-v))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hq).mpr
    convert H using 1 <;> dsimp only [v] <;> ring
  have hI : Integrable (fun w => L (Y u w)) P :=
    Integrable.of_bound (hL.comp (hY.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      1 (Eventually.of_forall fun w => hLB (Y u w))
  let K (p : ℝ × Ω) := J (Y (Real.toNNReal p.1) p.2)
  have hk : Measurable K :=
    hJ.comp (hY.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  letI : IsFiniteMeasure V :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hIK : Integrable K (V.prod P) :=
    Integrable.of_bound hk.aestronglyMeasurable (q : ℝ)⁻¹ (Eventually.of_forall fun p => hJB _)
  have hCross : Integrable (fun w => ∫ s, K (s,w) ∂V) P := hIK.integral_prod_right
  have hFub : (∫ w, ∫ s, K (s,w) ∂V ∂P) = ∫ s, ∫ w, K (s,w) ∂P ∂V := by
    rw [← integral_prod_symm K hIK,integral_prod K hIK]
  change (∫ w, L (Y u w) - ψ * (∫ s, K (s,w) ∂V) ∂P) = _ at hMean
  rw [integral_sub hI (hCross.const_mul ψ),integral_const_mul,hFub] at hMean
  change (∫ w, L (Y u w) ∂P) = _ + ψ * ∫ s, ∫ w, K (s,w) ∂P ∂V
  exact eq_add_of_sub_eq hMean
