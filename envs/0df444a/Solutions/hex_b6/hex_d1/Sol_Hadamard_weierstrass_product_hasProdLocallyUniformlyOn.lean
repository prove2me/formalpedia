-- Prove2me | solution 1 for Hadamard.weierstrass_product_hasProdLocallyUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:26:47.28035+00:00
-- url     : https://prove2.me/submissions/87ba1e34-cab3-42c2-bae4-0bfc15a4ca85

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
import Theorems.hex_f3.hex_bf.Thm_Hadamard_weierstrass_E_continuous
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
theorem _root_.solution
    (a : ℕ → ℂ) (p : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : Summable u)
    (h : ∀ᶠ n in atTop, ∀ z : ℂ, ‖(weierstrass_E (p n) (z / a n) - 1 : ℂ)‖ ≤ u n) :
    HasProdLocallyUniformlyOn (fun n z ↦ weierstrass_E (p n) (z / a n))
      (fun z ↦ ∏' n, weierstrass_E (p n) (z / a n)) (Set.univ : Set ℂ) := by
  classical
  -- Continuity of each `(z ↦ weierstrass_E (p n) (z / a n) - 1)` on `univ`.
  have hcts :
      ∀ n,
        ContinuousOn (fun z : ℂ => (weierstrass_E (p n) (z / a n) - 1 : ℂ))
          (Set.univ : Set ℂ) := by
    intro n
    have hE : Continuous (fun z : ℂ => weierstrass_E (p n) (z / a n)) :=
      (weierstrass_E_continuous (p n)).comp (by fun_prop)
    have h1 : Continuous (fun _z : ℂ => (1 : ℂ)) := continuous_const
    exact (hE.sub h1).continuousOn
  -- Turn the pointwise bound into the `∀ z ∈ univ` form expected by the library lemma.
  have h' :
      ∀ᶠ n in atTop, ∀ z ∈ (Set.univ : Set ℂ), ‖(weierstrass_E (p n) (z / a n) - 1 : ℂ)‖ ≤ u n := by
    filter_upwards [h] with n hn z hz
    simpa using hn z
  -- Apply the general theorem for products of the form `∏ (1 + gₙ z)`.
  have hprod :
      HasProdLocallyUniformlyOn
        (fun n z ↦ (1 : ℂ) + (weierstrass_E (p n) (z / a n) - 1))
        (fun z ↦ ∏' n, ((1 : ℂ) + (weierstrass_E (p n) (z / a n) - 1)))
        (Set.univ : Set ℂ) := by
    simpa using
      (Summable.hasProdLocallyUniformlyOn_nat_one_add (α := ℂ) (R := ℂ)
        (K := (Set.univ : Set ℂ)) (hK := isOpen_univ) hu h' hcts)
  -- Rewrite `1 + (E - 1) = E`.
  simpa using hprod
end Hadamard
