-- Prove2me | solution 1 for Hadamard.weierstrass_E_ne_zero_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:24:43.853467+00:00
-- url     : https://prove2.me/submissions/2ebaab9d-0614-4279-ad1f-f32848e913e0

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
import Theorems.hex_df.hex_8c.Thm_Hadamard_weierstrass_E_eq_zero_iff_general

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (p : ℕ) {w : ℂ} (hw : w ≠ 1) :
    weierstrass_E p w ≠ 0 :=
  fun h => hw ((weierstrass_E_eq_zero_iff_general p w).1 h)
end Hadamard
