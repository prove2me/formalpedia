-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_finite_forward_reciprocal_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:05.700375+00:00
-- url     : https://prove2.me/submissions/e2635e90-5da4-4996-9713-960d877a84d3

import Theorems.hex_c0.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_reciprocal_inverse_recovers_level
import Theorems.hex_ae.hex_0a.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_generator_zero_above_finite_cap
import Theorems.hex_1f.hex_d0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_transport_below_physical_cap
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (b u q : Time) (hq : 0 < (q : ℝ))
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hB : Clock.reciprocal X.path w b ≤ (u : Mass))
    (hPath : ContinuousWithinAt (fun t : Time => X.path t w) (Ici b) b)
    (hτ : (b : Mass) ≤ Levy.firstStrictNegative X.path w) :
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill w
      then Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) else 0
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
      ∫ s in Ioc (0 : ℝ) (u : ℝ), G (lampertiForward X kill w (Real.toNNReal s)) := by
  let A := Clock.reciprocal X.path w
  let F (z : Mass) := z.toReal * (expNegMass q z).toReal
  let K (s : ℝ) := F (lampertiForward X kill w (Real.toNNReal s))
  let a := (A b).toReal
  have ha : a ≤ (u : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hB
  have hFin : A b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hB
  have hKill : (b : Mass) ≤ kill w := hCap.trans_le (min_le_right _ _)
  have hT := Kyprianou.Ch10.LampertiRepair.actual_forward_transport_below_physical_cap X w kill hX b q hFin hKill hτ
  have hLevel (h : (b : Mass) = Clock.inverse A (u : Mass)) (hp : 0 < X.path b w) :
      A b = (u : Mass) := Kyprianou.Ch10.LampertiRepair.positive_finite_reciprocal_inverse_recovers_level (fun t => X.path t w) hX b u hPath hp hFin h.symm
  have hK0 : ∀ s ∈ Ioc a (u : ℝ), K s = 0 := by
    intro s hs
    have hs0 : 0 ≤ s := ENNReal.toReal_nonneg.trans hs.1.le
    have hS : A b < (Real.toNNReal s : Mass) :=
      (ENNReal.toReal_lt_toReal hFin ENNReal.coe_ne_top).mp (by
        change a < (Real.toNNReal s : ℝ)
        rw [Real.coe_toNNReal _ hs0]
        exact hs.1)
    exact Kyprianou.Ch10.LampertiRepair.actual_forward_generator_zero_above_finite_cap X w kill b u (Real.toNNReal s) q hCap hLevel hS
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have hKmeas : Measurable K := by
    let Y := fun s : ℝ => lampertiForward X kill w (Real.toNNReal s)
    have hYm : Measurable Y := hY.comp measurable_real_toNNReal
    change Measurable (fun s => (Y s).toReal * (expNegMass q (Y s)).toReal)
    apply hYm.ennreal_toReal.mul
    exact (Measurable.ite (hYm (measurableSet_singleton (⊤ : Mass))) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hYm.ennreal_toReal.const_mul (q : ℝ)).neg))).ennreal_toReal
  have hKB (s : ℝ) : ‖K s‖ ≤ (q : ℝ)⁻¹ := by
    let z := lampertiForward X kill w (Real.toNNReal s)
    by_cases hz : z = ⊤
    · simp [K,F,z,hz,inv_nonneg.mpr hq.le]
    change ‖z.toReal * (expNegMass q z).toReal‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    simp only [expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    let v := (q : ℝ) * z.toReal
    have hv : v ≤ Real.exp v := (le_add_of_nonneg_right (zero_le_one' ℝ)).trans (Real.add_one_le_exp v)
    have H := mul_le_mul_of_nonneg_right hv (Real.exp_nonneg (-v))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hq).mpr
    convert H using 1 <;> dsimp only [v] <;> ring
  have hKi : IntegrableOn K (Ioc (0 : ℝ) (u : ℝ)) := by
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (u : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hKmeas.aestronglyMeasurable (q : ℝ)⁻¹ (Eventually.of_forall hKB)
  change _ = ∫ s in Ioc (0 : ℝ) (u : ℝ), K s
  rw [hT]
  change (∫ s in Ioc (0 : ℝ) a, K s) = _
  rw [← Ioc_union_Ioc_eq_Ioc ENNReal.toReal_nonneg ha,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hKi.mono_set (Ioc_subset_Ioc_right ha)) (hKi.mono_set (Ioc_subset_Ioc_left ENNReal.toReal_nonneg))]
  rw [setIntegral_congr_fun measurableSet_Ioc hK0,integral_zero,add_zero]
