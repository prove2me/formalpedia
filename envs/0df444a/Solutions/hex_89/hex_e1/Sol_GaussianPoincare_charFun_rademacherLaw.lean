-- Prove2me | solution 1 for GaussianPoincare.charFun_rademacherLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:28.07868+00:00
-- url     : https://prove2.me/submissions/17b9f88c-ff7e-409d-b33e-cbffcc41e090

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_a8.hex_11.Thm_GaussianPoincare_charFun_map_sum_pi_const
import Theorems.hex_0f.hex_df.Thm_GaussianPoincare_charFun_rademacherMeasure

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] (t : ℝ) :
    charFun (rademacherLaw n).toMeasure t = (Real.cos (t / Real.sqrt n)) ^ n := by
  -- rademacherLaw n = (rademacherProductMeasure n).map (rademacherSumProd n)
  -- rademacherSumProd n x = (√n)⁻¹ * ∑ᵢ xᵢ
  have h1 : (rademacherLaw n).toMeasure =
      (rademacherProductMeasure n).map (rademacherSumProd n) := rfl
  rw [h1]
  -- Use charFun_map_mul: charFun (μ.map (r * ·)) t = charFun μ (r * t)
  have hmul : rademacherSumProd n = (fun x => (Real.sqrt n)⁻¹ * x) ∘ (fun x => ∑ i, x i) := by
    ext x; simp [rademacherSumProd]
  rw [hmul, ← Measure.map_map (measurable_const_mul _)
    (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))]
  rw [charFun_map_mul]
  -- Use charFun_map_sum_pi_const: charFun ((pi μ).map (∑)) t = (charFun μ t)^n
  have hprod : rademacherProductMeasure n = Measure.pi (fun _ : Fin n => rademacherMeasure) := rfl
  rw [hprod, charFun_map_sum_pi_const, charFun_rademacherMeasure]
  congr 1
  rw [div_eq_mul_inv, mul_comm]
end GaussianPoincare
