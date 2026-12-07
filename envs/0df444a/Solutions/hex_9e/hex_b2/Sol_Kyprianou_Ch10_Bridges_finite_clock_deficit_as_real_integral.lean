-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.finite_clock_deficit_as_real_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:14.477983+00:00
-- url     : https://prove2.me/submissions/aef4f47c-1ab5-44c3-af9a-f2798033822f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (q : Time) :
    1 - (∫⁻ w, expNegMass q (Z w : Mass) ∂μ) =
      ENNReal.ofReal (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) := by
  let g := fun w : Ω => Real.exp (-((q : ℝ) * (Z w : ℝ)))
  let f := fun w : Ω => 1 - g w
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgp (w : Ω) : 0 < g w := Real.exp_pos _
  have hg1 (w : Ω) : g w ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg (Z w).coe_nonneg))
  have hfn (w : Ω) : 0 ≤ f w := sub_nonneg.mpr (hg1 w)
  have hfi : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_const.sub hg).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      change ‖f w‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hfn w)]
      exact sub_le_self _ (hgp w).le
  have hE : expNegMass q ∘ (fun w => (Z w : Mass)) = fun w => ENNReal.ofReal (g w) := by
    funext w
    simp [expNegMass,g]
  change 1 - (∫⁻ w, (expNegMass q ∘ (fun w => (Z w : Mass))) w ∂μ) =
    ENNReal.ofReal (∫ w, f w ∂μ)
  rw [hE,ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfn)]
  have hEq (w : Ω) : ENNReal.ofReal (f w) = 1 - ENNReal.ofReal (g w) := by
    simpa only [f,ENNReal.ofReal_one] using ENNReal.ofReal_sub 1 (hgp w).le
  simp_rw [hEq]
  have hle (w : Ω) : ENNReal.ofReal (g w) ≤ (1 : Mass) :=
    ENNReal.ofReal_le_one.mpr (hg1 w)
  have hfin : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using
      (lintegral_mono (μ := μ) (g := fun _ => (1 : Mass)) hle))
  have hm : Measurable (fun w => ENNReal.ofReal (g w)) := ENNReal.measurable_ofReal.comp hg
  rw [lintegral_sub hm hfin (Eventually.of_forall hle)]
  simp
