-- Prove2me | solution 1 for Hadamard.weierstrass_E_small_disk_log_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:47.092984+00:00
-- url     : https://prove2.me/submissions/07bb658a-c6ae-4ddd-b189-e4de18108baa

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
import Theorems.hex_94.hex_21.Thm_Hadamard_weierstrass_E_small_disk_norm_sub_one_le
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (h : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    Real.log ‖weierstrass_E h z‖ ≤ 4 * ‖z‖ ^ (h + 1) := by
  have hE_ne : weierstrass_E h z ≠ 0 := by
    intro h0
    have hmul :
        (1 - z) * Complex.exp (∑ k ∈ Finset.range h, z ^ (k + 1) / (k + 1)) = 0 := by
      simpa [weierstrass_E] using h0
    have h' := mul_eq_zero.mp hmul
    cases h' with
    | inl h1 =>
        have hz1 : z = (1 : ℂ) := by
          have : (1 : ℂ) = z := sub_eq_zero.mp h1
          exact this.symm
        have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
          simpa [hz1] using hz
        linarith
    | inr h2 =>
        exact (Complex.exp_ne_zero _ h2).elim
  have hE_pos : 0 < ‖weierstrass_E h z‖ := norm_pos_iff.2 hE_ne
  have hnorm : ‖weierstrass_E h z‖ ≤ 1 + 4 * ‖z‖ ^ (h + 1) := by
    have htri : ‖weierstrass_E h z‖ ≤ ‖weierstrass_E h z - 1‖ + ‖(1 : ℂ)‖ := by
      have hdecomp : (weierstrass_E h z - 1) + (1 : ℂ) = weierstrass_E h z := by ring
      -- Triangle inequality, rewriting `((E - 1) + 1)` back to `E`.
      simpa [hdecomp] using (norm_add_le (weierstrass_E h z - 1) (1 : ℂ))
    have hE1 : ‖weierstrass_E h z - 1‖ ≤ 4 * ‖z‖ ^ (h + 1) :=
      weierstrass_E_small_disk_norm_sub_one_le h z hz
    have htri' : ‖weierstrass_E h z‖ ≤ 4 * ‖z‖ ^ (h + 1) + ‖(1 : ℂ)‖ :=
      le_trans htri (add_le_add_left hE1 _)
    -- `‖(1 : ℂ)‖ = 1`
    have htri'' : ‖weierstrass_E h z‖ ≤ 4 * ‖z‖ ^ (h + 1) + 1 := by
      simpa using htri'
    simpa [add_assoc, add_comm, add_left_comm] using htri''
  have hlog_le :
      Real.log ‖weierstrass_E h z‖ ≤ Real.log (1 + 4 * ‖z‖ ^ (h + 1)) :=
    Real.log_le_log hE_pos hnorm
  have hlog_upper : Real.log (1 + 4 * ‖z‖ ^ (h + 1)) ≤ 4 * ‖z‖ ^ (h + 1) := by
    have hpos : 0 < (1 + 4 * ‖z‖ ^ (h + 1) : ℝ) := by positivity
    simpa using (Real.log_le_sub_one_of_pos (x := (1 + 4 * ‖z‖ ^ (h + 1) : ℝ)) hpos)
  exact hlog_le.trans hlog_upper
end Hadamard
