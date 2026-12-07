-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compound_jump_kernel_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:16:56.071488+00:00
-- url     : https://prove2.me/submissions/9ff64bc9-198a-4d0c-bfcb-3df1500cc4ee

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (F : Measure Time) [IsProbabilityMeasure F] (hF : F {0} = 0) :
    Tendsto (fun q : ℝ => ∫ z : Time, (1 - Real.exp (-(q*(z : ℝ)))) ∂F) atTop (nhds 1) := by
  have H : Tendsto (fun q : ℝ => ∫ z : Time, (1 - Real.exp (-(q*(z : ℝ)))) ∂F) atTop
      (nhds (∫ _ : Time, (1 : ℝ) ∂F)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun q => (show Measurable (fun z : Time =>
        1 - Real.exp (-(q*(z : ℝ)))) by fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
      exact Eventually.of_forall fun z => by
        have H0 : 0 ≤ 1-Real.exp (-(q*(z : ℝ))) := sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq z.coe_nonneg)))
        rw [Real.norm_eq_abs,abs_of_nonneg H0]
        exact sub_le_self _ (Real.exp_pos _).le
    · exact integrable_const 1
    · have ha : ∀ᵐ z ∂F, z ≠ 0 := by simpa [ae_iff] using hF
      filter_upwards [ha] with z hz
      have hzR : 0 < (z : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
      have H := Real.tendsto_exp_atBot.comp
        ((tendsto_id : Tendsto (fun q : ℝ => q) atTop atTop).atTop_mul_const_of_neg (neg_lt_zero.mpr hzR))
      have H' := (tendsto_const_nhds (x := (1 : ℝ))).sub H
      simpa [Function.comp_def,mul_comm,neg_mul] using H'
  simpa using H
