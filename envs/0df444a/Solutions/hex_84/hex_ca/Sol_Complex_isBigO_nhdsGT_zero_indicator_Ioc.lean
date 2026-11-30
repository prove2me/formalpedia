-- Prove2me | solution 1 for Complex.isBigO_nhdsGT_zero_indicator_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:03.928444+00:00
-- url     : https://prove2.me/submissions/4e176dc1-3914-4264-822d-79d075f965f6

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
theorem _root_.solution {a : ℝ} {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 a)) :
    (Set.indicator (Ioc (0 : ℝ) a) K) =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  refine Asymptotics.isBigO_iff.2 ⟨max C 0, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  by_cases hta : t ≤ a
  · have htIoc : t ∈ Ioc (0 : ℝ) a := ⟨ht0, hta⟩
    rw [Set.indicator_of_mem htIoc]
    exact (hC t ⟨ht0.le, hta⟩).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) a => hta h.2), norm_zero]
    exact le_max_right _ _
end Complex
