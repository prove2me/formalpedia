-- Prove2me | solution 1 for Hadamard.maxModulus_mono_of_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:20:09.160818+00:00
-- url     : https://prove2.me/submissions/71e19fd3-b411-4525-812d-469fcc237dfc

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
import Theorems.hex_ea.hex_c3.Thm_Hadamard_maxModulus_le_of_forall_norm_le
import Theorems.hex_e7.hex_fa.Thm_Hadamard_norm_le_maxModulus_of_norm_le

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (hf : Differentiable ℂ f) {r R : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (h : r ≤ R) : maxModulus f r ≤ maxModulus f R := by
  have hcont : Continuous f := hf.continuous
  refine maxModulus_le_of_forall_norm_le f hcont hr ?_
  intro z hz
  have hz_le : ‖z‖ ≤ R := by
    simpa [hz.symm] using h
  exact norm_le_maxModulus_of_norm_le f hf hR hz_le
end Hadamard
