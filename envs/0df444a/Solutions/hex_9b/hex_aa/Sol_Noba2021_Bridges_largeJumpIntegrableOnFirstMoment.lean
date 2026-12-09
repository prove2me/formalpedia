-- Prove2me | solution 1 for Noba2021.Bridges.largeJumpIntegrableOnFirstMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:54.686717+00:00
-- url     : https://prove2.me/submissions/2e237307-f6b2-4bce-a4cd-8d6dfbcda8bf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (f d : ℝ → ℝ) (x : ℝ)
    (hf : Cline1 f d)
    (hm : Integrable (fun z : ℝ => |z|) (μ.restrict {z : ℝ | 1 ≤ |z|})) :
    Integrable (jumpIntegrand f d x) (μ.restrict {z : ℝ | 1 ≤ |z|}) := by
  obtain ⟨hc, _, B, C, hB, hC, hbound⟩ := hf
  let k := B * (|x| + 1) + C + |f x|
  have hki : Integrable (fun z : ℝ => k * |z|) (μ.restrict {z : ℝ | 1 ≤ |z|}) :=
    hm.const_mul k
  have hmeas : Measurable (jumpIntegrand f d x) := by
    have ha : Measurable (fun z : ℝ => f (x + z)) := hc.measurable.comp
      (measurable_const.add measurable_id)
    have ht : Measurable (fun z : ℝ => if |z| < 1 then d x * z else 0) :=
      Measurable.ite (measurableSet_lt measurable_abs measurable_const)
        (measurable_const.mul measurable_id) measurable_const
    exact (ha.sub measurable_const).sub ht
  refine hki.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet {z : ℝ | 1 ≤ |z|}
    from measurableSet_le measurable_const measurable_abs)] with z hz
  change 1 ≤ |z| at hz
  rw [Real.norm_eq_abs, jumpIntegrand, if_neg (not_lt.mpr hz), sub_zero]
  have h1 := abs_sub (f (x+z)) (f x)
  have h2 := hbound (x+z)
  have h3 := mul_le_mul_of_nonneg_left (abs_add_le x z) hB.le
  have h4 : 0 ≤ B * |x| + C + |f x| := by positivity
  have h5 := mul_nonneg h4 (sub_nonneg.mpr hz)
  dsimp [k]
  nlinarith
