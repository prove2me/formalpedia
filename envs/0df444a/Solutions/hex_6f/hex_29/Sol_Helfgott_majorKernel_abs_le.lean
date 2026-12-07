-- Prove2me | solution 1 for Helfgott.majorKernel_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T13:27:44.65151+00:00
-- url     : https://prove2.me/submissions/c94d68b4-2f11-43d0-8267-e29b489800db

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

open MeasureTheory
open Helfgott


theorem solution (u : ℝ) : |majorKernel u| ≤ 6 * u ^ 2 := by
  unfold majorKernel
  by_cases h : u ∈ Set.Icc (0 : ℝ) 2
  · rw [Set.indicator_of_mem h]
    obtain ⟨h0, h2⟩ := h
    have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
      linarith [Real.add_one_le_exp (-(u / 2))]
    have h3 : (1 - u / 2) ^ 3 ≤ Real.exp (-(u / 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h1 3
    have hexp : Real.exp (-(1 / 2)) ≤ 3 / 4 := by
      have hle : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        have h := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos (1 / 2 : ℝ))]
      nlinarith [hle]
    have key : (2 - u) ^ 3 * Real.exp (u - 1 / 2) ≤ 6 := by
      have e1 : (2 - u) ^ 3 = 8 * (1 - u / 2) ^ 3 := by ring
      have e2 : Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) =
          Real.exp (-(u / 2) - 1 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e1]
      calc 8 * (1 - u / 2) ^ 3 * Real.exp (u - 1 / 2)
          ≤ 8 * Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) := by gcongr
        _ = 8 * Real.exp (-(u / 2) - 1 / 2) := by
            rw [← e2]; ring
        _ ≤ 8 * Real.exp (-(1 / 2)) := by
            have hexp2 : Real.exp (-(u / 2) - 1 / 2) ≤ Real.exp (-(1 / 2)) :=
              Real.exp_le_exp.2 (by linarith)
            nlinarith [Real.exp_pos (-(u / 2) - 1 / 2), hexp2]
        _ ≤ 6 := by nlinarith [hexp]
    have hpos : 0 ≤ u ^ 2 * (2 - u) ^ 3 * Real.exp (u - 1 / 2) := by positivity
    rw [abs_of_nonneg hpos]
    calc u ^ 2 * (2 - u) ^ 3 * Real.exp (u - 1 / 2)
        = u ^ 2 * ((2 - u) ^ 3 * Real.exp (u - 1 / 2)) := by ring
      _ ≤ u ^ 2 * 6 := by gcongr
      _ = 6 * u ^ 2 := by ring
  · rw [Set.indicator_of_notMem h]
    simp
    positivity
