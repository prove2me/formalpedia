-- Prove2me | solution 1 for Hadamard.circleAverage_of_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:23:44.052518+00:00
-- url     : https://prove2.me/submissions/81dc4c28-b2bd-4627-af5b-54d59926f11d

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R)) :
    Real.circleAverage g 0 R = g 0 := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hR
  calc
    Real.circleAverage g 0 R
        = (2 * π * I)⁻¹ • ∮ z in C(0, R), (z - (0 : ℂ))⁻¹ • g z := by
          simpa using
            (Real.circleAverage_eq_circleIntegral (f := g) (c := (0 : ℂ)) (R := R) hRne)
    _ = g 0 := by
      simpa using
        (DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
          (R := R) (c := (0 : ℂ)) (w := (0 : ℂ)) (f := g) hg h0mem)
end Hadamard
