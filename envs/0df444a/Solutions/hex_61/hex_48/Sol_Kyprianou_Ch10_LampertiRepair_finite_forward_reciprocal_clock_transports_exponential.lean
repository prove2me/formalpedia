-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_forward_reciprocal_clock_transports_exponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:47:33.803567+00:00
-- url     : https://prove2.me/submissions/c04290f8-d982-4577-ae06-34c20bfc8f72

import Theorems.hex_aa.hex_22.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_inverse_pushes_lebesgue_to_weighted_time
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (X : Time → ℝ) (hX : Measurable X) (b q : Time)
    (hb : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
    let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toNNReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), Real.exp (-((q : ℝ)*X (Real.toNNReal r)))) =
      ∫ s in Ioc (0 : ℝ) (A b).toReal,
        X (g s) * Real.exp (-((q : ℝ)*X (g s))) := by
  let Y (t : Time) (_ : Unit) := Clock.positiveReciprocal (X t)
  let A := Clock.occupation Y ()
  let D (r : ℝ) := Y r.toNNReal ()
  let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toReal
  let f (r : ℝ) := X (Real.toNNReal r) * Real.exp (-((q : ℝ)*X (Real.toNNReal r)))
  let U := Ioc (0 : ℝ) (b : ℝ)
  let V := Ioc (0 : ℝ) (A b).toReal
  let vol : Measure ℝ := volume
  have hh : A b ≠ ⊤ := hb
  have hD : Measurable D := by
    have H := hX.comp measurable_real_toNNReal
    exact Measurable.ite (measurableSet_lt measurable_const H)
      (ENNReal.measurable_ofReal.comp H.inv) measurable_const
  have hFin : (∫⁻ r in U, D r ∂vol) ≠ ⊤ := by
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := vol))]
    exact hh
  have hAe : ∀ᵐ r ∂vol.restrict U, D r < ⊤ := ae_lt_top' hD.aemeasurable hFin
  have hf : Measurable f := by
    have H := hX.comp measurable_real_toNNReal
    exact H.mul (Real.continuous_exp.measurable.comp (H.const_mul (q : ℝ)).neg)
  have hg : Measurable g := by
    have H : Monotone (Clock.inverse A) := fun _ _ hst =>
      sInf_le_sInf (fun _ hz => ⟨hz.1,hst.trans_lt hz.2⟩)
    exact ENNReal.measurable_toReal.comp
      ((H.measurable.comp ENNReal.measurable_ofReal).min measurable_const)
  have hEq : (vol.restrict V).map g = (vol.withDensity D).restrict U := Kyprianou.Ch10.LampertiRepair.finite_occupation_inverse_pushes_lebesgue_to_weighted_time Y b hh
  have hPhys :
      (∫ r in U, f r ∂vol.withDensity D) =
        ∫ r in U, Real.exp (-((q : ℝ)*X (Real.toNNReal r))) ∂vol := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hD.aemeasurable hAe _ measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [hAe] with r hr
    have hp : 0 < X (Real.toNNReal r) := by
      by_contra! h
      simpa [D,Y,Clock.positiveReciprocal,not_lt_of_ge h] using hr
    simp only [D,Y,Clock.positiveReciprocal,hp,if_true,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),smul_eq_mul,f]
    rw [← mul_assoc, inv_mul_cancel₀ hp.ne',one_mul]
  have hOp : (∫ s in V, f (g s) ∂vol) = ∫ r in U, f r ∂vol.withDensity D := by
    rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,hEq]
  rw [← hPhys,← hOp]
  simp only [f,g,ENNReal.toNNReal_toReal_eq]
  rfl
