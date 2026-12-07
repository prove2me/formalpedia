-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.physical_compensator_converges_on_finite_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:18:34.374295+00:00
-- url     : https://prove2.me/submissions/5dedcf3f-c2bd-466d-adbf-f578621b7790

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (Y : Time → Mass) (hY : Measurable Y) (q : Time) (c : ℝ)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤) :
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal))))) := by
  let f (r : ℝ) : ℝ := (Y r.toNNReal).toReal *
    (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))
  let P := (volume : Measure ℝ).restrict (Ioi 0)
  have hYm : Measurable (fun r : ℝ => Y r.toNNReal) := hY.comp measurable_real_toNNReal
  have hFin : (∫⁻ r, Y r.toNNReal ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top hInt (lintegral_mono_set Ioi_subset_Ici_self)
  have hyI : Integrable (fun r : ℝ => (Y r.toNNReal).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hYm.aemeasurable hFin
  have hf : Measurable f := by
    exact hYm.ennreal_toReal.mul
      ((Real.continuous_exp.measurable.comp (hYm.ennreal_toReal.const_mul (q : ℝ)).neg).const_mul c)
  have hfI : Integrable f P := by
    apply (hyI.const_mul |c|).mono' hf.aestronglyMeasurable
    apply Eventually.of_forall
    intro r
    let y := Y r.toNNReal
    have hExp : Real.exp (-((q : ℝ)*y.toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
    change ‖y.toReal * (c * Real.exp (-((q : ℝ)*y.toReal)))‖ ≤ |c| *y.toReal
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (Real.exp_nonneg _)]
    rw [← mul_assoc,mul_comm y.toReal |c|]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) hExp
  have ht : Tendsto (fun x : Time => (x : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b.toNNReal] with x hx
    exact (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr hx)
  have H := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hfI ht
  apply H.congr
  intro t
  exact intervalIntegral.integral_of_le NNReal.zero_le_coe
