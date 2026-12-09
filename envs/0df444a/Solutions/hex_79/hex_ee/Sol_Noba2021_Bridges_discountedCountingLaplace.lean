-- Prove2me | solution 1 for Noba2021.Bridges.discountedCountingLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:43:07.075618+00:00
-- url     : https://prove2.me/submissions/ceb7d078-2a57-4edc-b1d7-2fb9be07c578

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (T : ℕ → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q) :
    (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (q*Real.exp (-q*t)) *
      (∑' n, if T n ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∂volume) =
    ∑' n, ENNReal.ofReal (disc q (T n)) := by
  let w (t : ℝ) := ENNReal.ofReal (q*Real.exp (-q*t))
  let I (n : ℕ) (t : ℝ) := if T n ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0
  have hw : Measurable w := by unfold w; fun_prop
  have hI (n : ℕ) : Measurable (I n) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    cases ht : T n with
    | top =>
      have he : {t : ℝ | (⊤ : WithTop ℝ≥0) ≤ (t.toNNReal : WithTop ℝ≥0)} = ∅ := by
        ext t
        change ((⊤ : WithTop ℝ≥0) ≤ (t.toNNReal : WithTop ℝ≥0)) ↔ False
        exact iff_false_intro (not_le_of_gt (WithTop.coe_lt_top _))
      rw [he]
      exact MeasurableSet.empty
    | coe s =>
      simpa only [ht, WithTop.coe_le_coe] using
        (measurableSet_le (f := fun _ : ℝ => s) (g := Real.toNNReal)
          measurable_const measurable_real_toNNReal)
  change (∫⁻ t in Ici (0:ℝ), w t * ∑' n, I n t ∂volume) = _
  simp_rw [← ENNReal.tsum_mul_left]
  have hh (n : ℕ) : AEMeasurable (fun t => w t * I n t) (volume.restrict (Ici (0:ℝ))) :=
    (hw.mul (hI n)).aemeasurable
  rw [lintegral_tsum hh]
  congr 1
  funext n
  cases ht : T n with
  | top =>
    have hz (t : ℝ) : I n t = 0 := by
      unfold I
      rw [ht,if_neg (not_le_of_gt (WithTop.coe_lt_top _))]
    simp only [hz,mul_zero,lintegral_zero,ht,show disc q (⊤:WithTop ℝ≥0)=0 from rfl,ENNReal.ofReal_zero]
  | coe s =>
    have he (t : ℝ) (ht0 : 0 ≤ t) : w t * I n t = (Ici (s:ℝ)).indicator w t := by
      have hh : T n ≤ (t.toNNReal:WithTop ℝ≥0) ↔ (s:ℝ) ≤ t := by
        rw [ht,WithTop.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ht0]
      by_cases h : (s:ℝ) ≤ t
      · simp only [I,if_pos (hh.mpr h),mul_one,indicator_of_mem (show t ∈ Ici (s:ℝ) from h)]
      · simp only [I,if_neg (fun H => h (hh.mp H)),mul_zero,indicator_of_notMem (show t ∉ Ici (s:ℝ) from h)]
    rw [setLIntegral_congr_fun measurableSet_Ici (fun t ht0 => he t ht0)]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr s.coe_nonneg),← restrict_Ioi_eq_restrict_Ici]
    have hi : IntegrableOn (fun u : ℝ => q*Real.exp (-q*u)) (Ioi (s:ℝ)) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) _).const_mul _
    change (∫⁻ u in Ioi (s:ℝ), ENNReal.ofReal (q*Real.exp (-q*u)) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun u => mul_nonneg hq.le (Real.exp_pos _).le)),
      integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    congr 1
    field_simp [hq.ne']
