-- Prove2me | solution 1 for MindUploadingTheory.mut23_modal_solution_equation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:06:43.733328+00:00
-- url     : https://prove2.me/submissions/ad001f0e-0a40-4011-8b1f-12439480f7a8

import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory MindUploadingTheory
open scoped BigOperators

theorem solution {n : ℕ} (rates a : Fin n → ℝ) (u : ℝ → Fin n → ℝ) (hu : Continuous u) :
    MUT_ModalState rates a u 0 = a ∧
    ∀ t : ℝ, ∀ i : Fin n,
      HasDerivAt (fun s => MUT_ModalState rates a u s i)
        (-(rates i) * MUT_ModalState rates a u t i + u t i) t := by
  constructor
  · funext i
    simp [MUT_ModalState]
  · intro t i
    let r := rates i
    let g (s : ℝ) := Real.exp (r * s) * u s i
    let I (s : ℝ) := ∫ y in (0 : ℝ)..s, g y
    have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_apply i).comp hu)
    have hI : HasDerivAt I (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have heq (s : ℝ) :
        MUT_ModalState rates a u s i = Real.exp (-r * s) * (a i + I s) := by
      unfold MUT_ModalState
      change Real.exp (-r * s) * a i + (∫ y in (0 : ℝ)..s,
        Real.exp (-r * (s-y)) * u y i) = _
      rw [mul_add]
      congr 1
      change (∫ y in (0 : ℝ)..s, Real.exp (-r * (s-y)) * u y i) =
        Real.exp (-r*s) * (∫ y in (0 : ℝ)..s, g y)
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [heq]
    have hExp := (((hasDerivAt_id t).const_mul (-r)).exp)
    convert hExp.mul (hI.const_add (a i)) using 1 <;> try rfl
    simp only [id_eq, mul_one, g]
    have hcancel : Real.exp (-r*t) * Real.exp (r*t) = 1 := by
      rw [← Real.exp_add, show -r*t + r*t = 0 by ring, Real.exp_zero]
    calc
      _ = -(rates i) * (Real.exp (-r*t) * (a i + I t)) +
          (Real.exp (-r*t) * Real.exp (r*t)) * u t i := by rw [hcancel, one_mul]
      _ = _ := by
        change -r * (Real.exp (-r*t) * (a i + I t)) +
          (Real.exp (-r*t) * Real.exp (r*t)) * u t i =
          (Real.exp (-r*t) * -r) * (a i + I t) + Real.exp (-r*t) * (Real.exp (r*t) * u t i)
        ring
