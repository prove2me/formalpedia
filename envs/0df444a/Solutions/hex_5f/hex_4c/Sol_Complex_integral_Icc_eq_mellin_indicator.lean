-- Prove2me | solution 1 for Complex.integral_Icc_eq_mellin_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:50.030814+00:00
-- url     : https://prove2.me/submissions/ec0f7376-7f49-442e-ba1b-5d4fa0e2478c

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {α : ℂ} {a : ℝ} {K : ℝ → ℂ} :
    (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * K t) =
      mellin (Set.indicator (Ioc (0 : ℝ) a) K) α := by
  unfold mellin
  simp_rw [smul_eq_mul]
  have hmul :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * Set.indicator (Ioc (0 : ℝ) a) K t) =
        ∫ t in Ioi (0 : ℝ),
          Set.indicator (Ioc (0 : ℝ) a) (fun t => (t : ℂ) ^ (α - 1) * K t) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    exact (Set.indicator_mul_right (Ioc (0 : ℝ) a)
      (fun t => (t : ℂ) ^ (α - 1)) K).symm
  rw [hmul, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, integral_Icc_eq_integral_Ioc]
end Complex
