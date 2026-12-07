-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reciprocal_budget_bounds_killed_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:56:53.27877+00:00
-- url     : https://prove2.me/submissions/c3014af9-4659-42bc-993b-c4d320aed47b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution
    (exponential_bound : ∀ (q : ℝ) (hq : 0 < q) (x : ℝ),
    ENNReal.ofReal (Real.exp (-(q*x))) ≤
      ENNReal.ofReal q⁻¹ * Clock.positiveReciprocal x)
    (f : Time → ℝ) (hf : Measurable f)
    (q : ℝ) (hq : 0 < q) (kill : Mass) (u t : Time)
    (hb : Clock.reciprocal (fun r (_ : Unit) => f r) () t ≤ (u : Mass)) :
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill
      then Real.exp (-(q*f (Real.toNNReal r))) else 0
    IntegrableOn L (Ioc (0 : ℝ) (t : ℝ)) ∧
      (∫ r in Ioc (0 : ℝ) (t : ℝ), L r) ∈ Icc (0 : ℝ) (q⁻¹*(u : ℝ)) := by
  let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill
    then Real.exp (-(q*f (Real.toNNReal r))) else 0
  let I := Ioc (0 : ℝ) (t : ℝ)
  let a := fun r : ℝ => Clock.positiveReciprocal (f (Real.toNNReal r))
  have hTm : Measurable (fun r : ℝ => (Real.toNNReal r : Mass)) :=
    ENNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable
  have hLm : Measurable L := by
    refine Measurable.ite (measurableSet_lt hTm measurable_const) ?_ measurable_const
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hf.comp continuous_real_toNNReal.measurable)).neg)
  have ha : Measurable a := by
    have hg : Measurable Clock.positiveReciprocal := Measurable.ite measurableSet_Ioi
      (measurable_inv : Measurable (fun r : ℝ => r⁻¹)).ennreal_ofReal measurable_const
    exact hg.comp (hf.comp continuous_real_toNNReal.measurable)
  have hl (r : ℝ) : 0 ≤ L r := by unfold L; split_ifs <;> positivity
  have hExp (r : ℝ) : ENNReal.ofReal (L r) ≤ ENNReal.ofReal q⁻¹ * a r := by
    by_cases h : (Real.toNNReal r : Mass) < kill
    · simpa only [L,h,if_pos,a] using exponential_bound q hq (f (Real.toNNReal r))
    · simp [L,h]
  have hA : (∫⁻ r in I, a r) ≤ (u : Mass) :=
    (lintegral_mono_set Ioc_subset_Icc_self).trans hb
  have hBound : (∫⁻ r in I, ENNReal.ofReal (L r)) ≤ ENNReal.ofReal (q⁻¹*(u : ℝ)) := by
    refine (lintegral_mono hExp).trans ?_
    rw [lintegral_const_mul _ ha, ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
    simp only [ENNReal.ofReal_coe_nnreal]
    gcongr
  have hFin : (∫⁻ r in I, ENNReal.ofReal (L r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hLm.aestronglyMeasurable
    (Eventually.of_forall hl)).1 hFin,?_⟩
  rw [mem_Icc,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hl) hLm.aestronglyMeasurable]
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have hc : 0 ≤ q⁻¹*(u : ℝ) := mul_nonneg (inv_nonneg.mpr hq.le) u.coe_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal hc)
