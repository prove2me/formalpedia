-- Prove2me | solution 1 for Hadamard.maxModulus_subseq_bound_of_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:17:00.14247+00:00
-- url     : https://prove2.me/submissions/4031a627-8a48-439e-a120-b6ae5d8f508f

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

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (ρ : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hord : order f = ρ)
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ =>
      if r > 0 ∧ maxModulus f r > 1 then
        Real.log (Real.log (maxModulus f r)) / Real.log r
      else 0)) :
    ∃ r0 : ℕ → ℝ, Filter.Tendsto r0 atTop atTop ∧ (∀ n, 0 < r0 n) ∧
      ∀ n, maxModulus f (r0 n) ≤ Real.exp ((r0 n) ^ (ρ + ε)) := by
  classical
  classical
  let u : ℝ → ℝ := fun r : ℝ =>
    if r > 0 ∧ maxModulus f r > 1 then
      Real.log (Real.log (maxModulus f r)) / Real.log r
    else 0
  have hu_limsup : Filter.limsup u atTop = ρ := by
    simpa [order, u] using hord
  have hu_event : ∀ᶠ r : ℝ in atTop, u r < ρ + ε :=
    eventually_lt_add_pos_of_limsup_le (by simpa [u] using hu_bdd) (le_of_eq hu_limsup) hε
  rcases (eventually_atTop.1 hu_event) with ⟨R, hR⟩
  let R' : ℝ := max R 2
  let r0 : ℕ → ℝ := fun n => max R' ((n : ℝ) + 2)
  have hr0_ge_R : ∀ n, R ≤ r0 n := by
    intro n
    have hRR' : R ≤ R' := le_max_left _ _
    exact le_trans hRR' (le_max_left _ _)
  have hr0_ge2 : ∀ n, 2 ≤ r0 n := by
    intro n
    have h2R' : 2 ≤ R' := le_max_right _ _
    exact le_trans h2R' (le_max_left _ _)
  have hr0_pos : ∀ n, 0 < r0 n := by
    intro n
    linarith [hr0_ge2 n]
  have hr0_tendsto : Filter.Tendsto r0 atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro b
    have hb : ∀ᶠ n : ℕ in atTop, b ≤ (n : ℝ) := by
      simpa using (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b))
    have hb' : ∀ᶠ n : ℕ in atTop, b ≤ (n : ℝ) + 2 :=
      hb.mono (fun n hn => le_trans hn (by linarith))
    exact hb'.mono (fun n hn => le_trans hn (le_max_right _ _))
  refine ⟨r0, hr0_tendsto, hr0_pos, ?_⟩
  intro n
  set r : ℝ := r0 n
  have hr_ge2 : 2 ≤ r := by
    simpa [r] using hr0_ge2 n
  have hr_pos : 0 < r := by
    linarith [hr_ge2]
  have hr_gt1 : 1 < r := by
    linarith [hr_ge2]
  have hr_geR : R ≤ r := by
    simpa [r] using hr0_ge_R n
  have hu_r : u r < ρ + ε := hR r hr_geR
  by_cases hM : maxModulus f r > 1
  · have hu_ratio :
        Real.log (Real.log (maxModulus f r)) / Real.log r < ρ + ε := by
        have hcond : r > 0 ∧ maxModulus f r > 1 := ⟨hr_pos, hM⟩
        simpa [u, hcond] using hu_r
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    have hloglog :
        Real.log (Real.log (maxModulus f r)) < (ρ + ε) * Real.log r :=
      (div_lt_iff₀ hlogr_pos).1 hu_ratio
    have hlogM_pos : 0 < Real.log (maxModulus f r) := Real.log_pos hM
    have hlogM_lt :
        Real.log (maxModulus f r) < r ^ (ρ + ε) := by
      have h :
          Real.exp (Real.log (Real.log (maxModulus f r))) <
            Real.exp ((ρ + ε) * Real.log r) :=
        Real.exp_lt_exp.mpr hloglog
      have h' : Real.log (maxModulus f r) < Real.exp ((ρ + ε) * Real.log r) := by
        simpa [Real.exp_log hlogM_pos] using h
      simpa [mul_comm, Real.rpow_def_of_pos hr_pos] using h'
    have hM_pos : 0 < maxModulus f r := lt_trans (by linarith) hM
    have hM_lt :
        maxModulus f r < Real.exp (r ^ (ρ + ε)) := by
      have h : Real.exp (Real.log (maxModulus f r)) < Real.exp (r ^ (ρ + ε)) :=
        Real.exp_lt_exp.mpr hlogM_lt
      simpa [Real.exp_log hM_pos] using h
    exact le_of_lt hM_lt
  · have hM_le1 : maxModulus f r ≤ 1 := le_of_not_gt hM
    have h_exp_ge1 : 1 ≤ Real.exp (r ^ (ρ + ε)) :=
      Real.one_le_exp (Real.rpow_nonneg (le_of_lt hr_pos) _)
    exact le_trans hM_le1 h_exp_ge1
end Hadamard
