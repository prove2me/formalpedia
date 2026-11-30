-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.expWeightPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:12:39.267869+00:00
-- url     : https://prove2.me/submissions/210ee5e6-88c8-4f9b-b58b-5cd71a52ecb1

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Integrate the elementary exponential weight by substitution. -/
theorem solution (beta v : ℝ) (hb : 0 < beta) :
    (∫ t in (0 : ℝ)..v, beta * Real.exp (-beta*t)) =
      1 - Real.exp (-beta*v) := by
  have hn : -beta ≠ 0 := neg_ne_zero.mpr (ne_of_gt hb)
  have h := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := v) (c := -beta) Real.exp hn
  rw [integral_exp] at h
  simp only [mul_zero, Real.exp_zero, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, h]
  field_simp [ne_of_gt hb] <;> ring

