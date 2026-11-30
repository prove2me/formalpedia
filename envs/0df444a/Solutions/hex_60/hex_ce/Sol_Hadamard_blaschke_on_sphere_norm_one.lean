-- Prove2me | solution 1 for Hadamard.blaschke_on_sphere_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:23:51.184807+00:00
-- url     : https://prove2.me/submissions/57c1faf4-46ef-4199-959e-b58c1f56766f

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
theorem _root_.solution (a z : ℂ) (R : ℝ)
    (hz : ‖z‖ = R) (ha : ‖a‖ < R) :
    ‖(R^2 - (conj a) * z) / (R * (z - a))‖ = 1 := by
  have hRpos : 0 < R := lt_of_le_of_lt (by simp) ha
  have hz_ne_a : z ≠ a := by
    intro hza
    have : ‖a‖ = R := by simpa [hza] using hz
    exact (ne_of_lt ha) this
  have hzmul : z * conj z = (R^2 : ℂ) := by
    have hzmul' : z * conj z = ((R : ℂ)^2) := by
      simpa [hz] using (mul_conj' z)
    have : ((R : ℂ)^2) = (R^2 : ℂ) := by
      norm_cast
    simpa [this] using hzmul'
  have hnum : (R^2 - (conj a) * z) = z * conj (z - a) := by
    calc
      (R^2 - (conj a) * z) = z * conj z - (conj a) * z := by
        simp [hzmul]
      _ = z * (conj z - conj a) := by
        ring
      _ = z * conj (z - a) := by
        simp
  have hnorm_num : ‖(R^2 - (conj a) * z)‖ = R * ‖z - a‖ := by
    calc
      ‖(R^2 - (conj a) * z)‖ = ‖z * conj (z - a)‖ := by simp [hnum]
      _ = ‖z‖ * ‖conj (z - a)‖ := by
        simp
      _ = ‖z‖ * ‖z - a‖ := by
        rw [norm_conj (z - a)]
      _ = R * ‖z - a‖ := by simp [hz]
  have hnorm_den : ‖R * (z - a)‖ = R * ‖z - a‖ := by
    calc
      ‖R * (z - a)‖ = ‖(R : ℂ) * (z - a)‖ := by rfl
      _ = ‖(R : ℂ)‖ * ‖z - a‖ := by
        simp
      _ = ‖R‖ * ‖z - a‖ := by simp [Complex.norm_real]
      _ = |R| * ‖z - a‖ := by simp [Real.norm_eq_abs]
      _ = R * ‖z - a‖ := by simp [abs_of_pos hRpos]
  have hne : R * ‖z - a‖ ≠ 0 := by
    refine mul_ne_zero (ne_of_gt hRpos) ?_
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz_ne_a)
  rw [norm_div, hnorm_num, hnorm_den]
  simp [hne]
end Hadamard
