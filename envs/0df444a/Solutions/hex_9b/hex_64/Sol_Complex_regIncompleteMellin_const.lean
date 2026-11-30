-- Prove2me | solution 1 for Complex.regIncompleteMellin_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:36:19.860126+00:00
-- url     : https://prove2.me/submissions/5baa12a4-2d42-4bbf-9ffe-8fcdbf4e662f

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
public import Theorems.hex_16.hex_56.Thm_Complex_integral_Icc_cpow

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 < a) (c : ℂ) :
    regIncompleteMellin α a (fun _ => c) =
      c * (a : ℂ) ^ α * (Gamma (α + 1))⁻¹ := by
  have hmul :
      (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * c) =
        (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1)) * c :=
    MeasureTheory.integral_mul_const (μ := volume.restrict (Icc (0 : ℝ) a))
      (f := fun t : ℝ => (t : ℂ) ^ (α - 1)) c
  unfold regIncompleteMellin
  rw [hmul, integral_Icc_cpow hα ha, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one α]
  have hne : α ≠ 0 := ne_zero_of_re_pos hα
  field_simp [hne]
end Complex
