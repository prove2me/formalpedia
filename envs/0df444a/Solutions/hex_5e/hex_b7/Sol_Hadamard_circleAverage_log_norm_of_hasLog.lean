-- Prove2me | solution 1 for Hadamard.circleAverage_log_norm_of_hasLog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:30:09.002256+00:00
-- url     : https://prove2.me/submissions/adb331cd-f514-4061-b07a-0dfd3bfe965c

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
import Theorems.hex_82.hex_69.Thm_Hadamard_circleAverage_of_analytic
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution
    (f : ℂ → ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R))
    (hexp : ∀ z, ‖z‖ ≤ R → f z = Complex.exp (g z)) :
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R = Real.log ‖f 0‖ := by
  classical
  have hlog_eq_re :
      Set.EqOn (fun z : ℂ => Real.log ‖f z‖) (fun z : ℂ => (g z).re)
        (Metric.sphere (0 : ℂ) |R|) := by
    intro z hz
    have hz_norm : ‖z‖ = |R| := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_le : ‖z‖ ≤ R := by
      have : ‖z‖ = R := by simpa [abs_of_pos hR] using hz_norm
      exact this.le
    have hfz : f z = Complex.exp (g z) := hexp z hz_le
    simp [hfz, Complex.norm_exp, Real.log_exp]
  have hlog_avg :
      Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R
        = Real.circleAverage (fun z : ℂ => (g z).re) 0 R := by
    simpa using Real.circleAverage_congr_sphere (c := (0 : ℂ)) (R := R) hlog_eq_re
  have hg_int : CircleIntegrable g (0 : ℂ) R := by
    have hg_cont :
        ContinuousOn g (Metric.sphere (0 : ℂ) R) :=
      (hg.continuousOn_ball.mono Metric.sphere_subset_closedBall)
    exact hg_cont.circleIntegrable (c := (0 : ℂ)) (R := R) (le_of_lt hR)
  have hre_avg :
      Real.circleAverage (fun z : ℂ => (g z).re) 0 R = (g 0).re := by
    have hre :
        Real.circleAverage (fun z : ℂ => (g z).re) 0 R = (Real.circleAverage g 0 R).re := by
      simpa [Function.comp_def] using
        (Complex.reCLM.circleAverage_comp_comm (c := (0 : ℂ)) (R := R) (f := g) hg_int)
    have hg_avg : Real.circleAverage g 0 R = g 0 := circleAverage_of_analytic g R hR hg
    simpa [hg_avg] using hre
  have hlog0 : Real.log ‖f 0‖ = (g 0).re := by
    have hf0 : f 0 = Complex.exp (g 0) := by
      simpa using (hexp 0 (by simpa using (le_of_lt hR)))
    simp [hf0, Complex.norm_exp, Real.log_exp]
  calc
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R
        = Real.circleAverage (fun z : ℂ => (g z).re) 0 R := hlog_avg
    _ = (g 0).re := hre_avg
    _ = Real.log ‖f 0‖ := hlog0.symm
end Hadamard
