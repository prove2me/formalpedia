-- Prove2me | solution 1 for Noba2018.Periodic.expDividedDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:54.989334+00:00
-- url     : https://prove2.me/submissions/c1006261-0377-434d-aef2-f400bd27c3f8

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false

private theorem expSegment (k : ℝ) (hk : k ≠ 0) (b : ℝ) :
    (∫ y in (0:ℝ)..b, Real.exp (k*y)) = (Real.exp (k*b)-1)/k := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k*z)/k) (Real.exp (k*y)) y := by
    have H := (((hasDerivAt_id y).const_mul k).exp).div_const k
    simpa [id_eq, mul_div_cancel_right₀ _ hk] using H
  have Hc : Continuous (fun z : ℝ => Real.exp (k*z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Hc.intervalIntegrable 0 b)]
  simp [sub_div]

theorem solution (α z j : ℝ) :
    Real.exp (-z*j)-Real.exp (-α*j) =
      -(z-α)*(∫ u in (0:ℝ)..j, Real.exp (-z*u)*Real.exp (-α*(j-u))) := by
  by_cases he : z = α
  · simp [he]
  let k := α-z
  have hk : k ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hI : (∫ u in (0:ℝ)..j, Real.exp (-z*u)*Real.exp (-α*(j-u))) =
      Real.exp (-α*j)*(∫ u in (0:ℝ)..j, Real.exp (k*u)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _hu
    change Real.exp (-z*u)*Real.exp (-α*(j-u)) = Real.exp (-α*j)*Real.exp (k*u)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [k]
    ring
  have hE : Real.exp (-α*j)*Real.exp (k*j) = Real.exp (-z*j) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [k]
    ring
  rw [hI, expSegment k hk j, ← hE]
  have hk' : -(z-α) = k := by dsimp [k]; ring
  rw [hk']
  field_simp [hk] <;> ring

