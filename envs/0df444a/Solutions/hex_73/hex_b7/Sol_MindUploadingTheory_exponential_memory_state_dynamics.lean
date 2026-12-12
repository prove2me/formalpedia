-- Prove2me | solution 1 for MindUploadingTheory.exponential_memory_state_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:06:43.92857+00:00
-- url     : https://prove2.me/submissions/0452c065-c626-4e19-bf6d-04ba9b9d0d08

import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory MindUploadingTheory

theorem solution (beta b : ℝ) (u : ℝ → ℝ) (hu : Continuous u) :
    expMemoryState beta b u 0 = 0 ∧
    ∀ t : ℝ, HasDerivAt (expMemoryState beta b u)
      (-beta * expMemoryState beta b u t + b * u t) t := by
  constructor
  · simp [expMemoryState]
  · intro t
    let g (s : ℝ) := Real.exp (beta*s) * b * u s
    let I (s : ℝ) := ∫ y in (0 : ℝ)..s, g y
    have hg : Continuous g :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul hu
    have hI : HasDerivAt I (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have heq : expMemoryState beta b u = fun s => Real.exp (-beta*s) * I s := by
      funext s
      unfold expMemoryState
      change (∫ y in (0 : ℝ)..s, Real.exp (-beta*(s-y)) * b * u y) =
        Real.exp (-beta*s) * (∫ y in (0 : ℝ)..s, g y)
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [g]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [heq]
    have hExp := (((hasDerivAt_id t).const_mul (-beta)).exp)
    convert hExp.mul hI using 1 <;> try rfl
    simp only [id_eq, mul_one, g]
    have hcancel : Real.exp (-beta*t) * Real.exp (beta*t) = 1 := by
      rw [← Real.exp_add, show -beta*t + beta*t = 0 by ring, Real.exp_zero]
    calc
      _ = -beta * (Real.exp (-beta*t) * I t) +
          (Real.exp (-beta*t) * Real.exp (beta*t)) * (b * u t) := by rw [hcancel, one_mul]
      _ = _ := by ring
