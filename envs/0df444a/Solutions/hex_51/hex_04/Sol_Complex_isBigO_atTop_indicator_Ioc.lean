-- Prove2me | solution 1 for Complex.isBigO_atTop_indicator_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:02.378467+00:00
-- url     : https://prove2.me/submissions/05d96d10-4811-4ea8-87a7-d688da8aa1df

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
theorem _root_.solution {a : ℝ} (K : ℝ → ℂ) (b : ℝ) :
    (Set.indicator (Ioc (0 : ℝ) a) K) =O[atTop] fun t : ℝ => t ^ (-b) := by
  refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
  filter_upwards [eventually_gt_atTop a] with t (ht : a < t)
  have hnot : t ∉ Ioc (0 : ℝ) a := fun h => (not_le_of_gt ht) h.2
  simp [Set.indicator_of_notMem hnot]
end Complex
