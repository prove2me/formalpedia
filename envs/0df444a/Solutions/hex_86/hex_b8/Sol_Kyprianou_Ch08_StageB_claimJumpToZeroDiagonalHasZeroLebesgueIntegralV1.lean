-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:50:38.623553+00:00
-- url     : https://prove2.me/submissions/9acff4e7-9e17-4265-a934-8d7e037eb0ee

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν] :
    (∫⁻ y : ℝ, ν {z : ℝ | y+z=0} ∂volume) = 0 := by
  let B : Set (ℝ × ℝ) := {p | p.1+p.2=0}
  let f : ℝ × ℝ → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hm : Measurable f := measurable_const.indicator
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const)
  have hR (y : ℝ) : (∫⁻ z, f (y,z) ∂ν) = ν {z : ℝ | y+z=0} := by
    change (∫⁻ z, ({z : ℝ | y+z=0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν) = _
    have he : {z : ℝ | y+z=0} = {-y} := by
      ext z
      change y+z=0 ↔ z=-y
      constructor <;> intro h <;> linarith
    rw [he,lintegral_indicator (measurableSet_singleton _),
      lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hL (z : ℝ) : (∫⁻ y, f (y,z) ∂volume) = 0 := by
    have he : {y : ℝ | y+z=0} = {-z} := by ext y; simp [add_eq_zero_iff_eq_neg]
    change (∫⁻ y, ({y : ℝ | y+z=0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume) = 0
    rw [he,lintegral_indicator (measurableSet_singleton _),lintegral_const,one_mul,
      Measure.restrict_apply_univ,measure_singleton]
  simp_rw [← hR]
  have hh : AEMeasurable (Function.uncurry (fun y z : ℝ => f (y,z))) (volume.prod ν) := hm.aemeasurable
  rw [lintegral_lintegral_swap hh]
  simp_rw [hL, lintegral_zero]
