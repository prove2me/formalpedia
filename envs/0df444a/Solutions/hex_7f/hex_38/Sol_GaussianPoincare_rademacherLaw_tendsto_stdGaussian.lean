-- Prove2me | solution 1 for GaussianPoincare.rademacherLaw_tendsto_stdGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:06.349035+00:00
-- url     : https://prove2.me/submissions/6d6c38cf-c498-44dd-a2c9-4c7c0e804c50

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_89.hex_e1.Thm_GaussianPoincare_charFun_rademacherLaw
import Theorems.hex_6f.hex_e7.Thm_GaussianPoincare_charFun_stdGaussian
import Theorems.hex_71.hex_66.Thm_GaussianPoincare_tendsto_cos_pow_exp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution :
    Tendsto (fun n : ℕ => rademacherLaw (n + 1)) atTop (𝓝 stdGaussian) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  -- Characteristic function of rademacherLaw (n+1) equals (cos(t/√(n+1)))^(n+1)
  have hcf (n : ℕ) : charFun (rademacherLaw (n + 1)).toMeasure t =
      (↑(Real.cos (t / Real.sqrt (n + 1))) : ℂ)^(n + 1) := by
    rw [charFun_rademacherLaw]
    simp only [Nat.cast_add, Nat.cast_one]
  -- Characteristic function of stdGaussian equals exp(-t²/2)
  have hstd : charFun stdGaussian.toMeasure t = Complex.exp (-(t^2 / 2)) := charFun_stdGaussian t
  -- Rewrite goal using these facts
  simp_rw [hcf, hstd]
  -- The goal is: Tendsto (fun n ↦ cos(t/√(↑n+1))^(n+1)) atTop (𝓝 (exp(-t²/2)))
  -- We have tendsto_cos_pow_exp: Tendsto (fun n ↦ cos(t/√↑n)^n) atTop (𝓝 (exp(-t²/2)))
  -- Need to show (↑n + 1) = ↑(n+1)
  have heq : (fun n : ℕ => (↑(Real.cos (t / Real.sqrt ((n : ℝ) + 1))) : ℂ) ^ (n + 1)) =
      (fun n : ℕ => (↑(Real.cos (t / Real.sqrt (n : ℝ))) : ℂ) ^ n) ∘ (fun n : ℕ => n + 1) := by
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [heq]
  exact (tendsto_cos_pow_exp t).comp (tendsto_add_atTop_nat 1)
end GaussianPoincare
