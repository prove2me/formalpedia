-- Prove2me | solution 1 for GaussianSobolev.stdMollifierEps_integral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:59.198119+00:00
-- url     : https://prove2.me/submissions/929d1765-cbf7-433e-8e5d-92628c6a95c1

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_b2.hex_6e.Thm_GaussianSobolev_stdMollifier_integral_eq_one

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∫ x, stdMollifierEps ε x = 1 := by
  unfold stdMollifierEps
  rw [MeasureTheory.integral_const_mul]
  -- Change of variables: x/ε = ε⁻¹ • x
  have h_eq : (fun x => stdMollifier (x / ε)) = (fun x => stdMollifier (ε⁻¹ • x)) := by
    ext x; simp [div_eq_inv_mul, smul_eq_mul]
  rw [h_eq]
  -- Use integral_comp_smul: ∫ f(R • x) = |R^{-dim}| • ∫ f(x)
  -- For dim = 1: ∫ f(ε⁻¹ • x) = |ε| • ∫ f(x)
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg volume stdMollifier ε⁻¹ (hR := inv_nonneg.mpr hε.le)]
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  simp only [hdim, pow_one, inv_inv, smul_eq_mul, stdMollifier_integral_eq_one, mul_one]
  field_simp
end GaussianSobolev
