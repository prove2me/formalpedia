-- Prove2me | solution 1 for Complex.taylorWithinEval_succ_pred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:48.288832+00:00
-- url     : https://prove2.me/submissions/f97f5742-a22e-427d-b2a0-6e1843ef76b4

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
theorem _root_.solution {N : ℕ} (hN : 0 < N) (K : ℝ → ℂ) (a x : ℝ) :
    taylorWithinEval K N (Icc (0 : ℝ) a) 0 x =
      taylorWithinEval K (N - 1) (Icc 0 a) 0 x +
        ((N.factorial : ℝ)⁻¹ * x ^ N) • iteratedDerivWithin N K (Icc 0 a) 0 := by
  simp_rw [taylor_within_apply, sub_zero]
  rw [Finset.sum_range_succ, Nat.sub_add_cancel hN]
end Complex
