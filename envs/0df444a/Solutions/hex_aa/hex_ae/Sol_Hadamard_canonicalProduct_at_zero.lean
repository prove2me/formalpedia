-- Prove2me | solution 1 for Hadamard.canonicalProduct_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:47:21.437247+00:00
-- url     : https://prove2.me/submissions/1d4e6862-3085-493a-b394-4998d6758c4b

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
import Theorems.hex_30.hex_06.Thm_Hadamard_weierstrass_E_zero_arg
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProductPartial_empty

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
variable {d : ℕ} {zeros : ℕ → ℂ}
namespace Hadamard
theorem _root_.solution (d : ℕ) (zeros : ℕ → ℂ) :
    canonicalProduct d zeros 0 = 1 := by
  -- Each factor equals 1 at z = 0, so the infinite product is 1.
  classical
  have hfac : (fun n => weierstrass_E d (0 / zeros n)) = fun _n => (1 : ℂ) := by
    funext n; simp [weierstrass_E_zero_arg]
  rw [canonicalProduct, hfac]
  exact tprod_one
end Hadamard
