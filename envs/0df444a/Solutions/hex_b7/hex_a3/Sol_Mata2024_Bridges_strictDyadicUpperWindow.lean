-- Prove2me | solution 1 for Mata2024.Bridges.strictDyadicUpperWindow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:46:43.408134+00:00
-- url     : https://prove2.me/submissions/97fa7fb4-23cf-4ef3-a3a1-004c89a50964

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (n : ℕ) (s : ℝ≥0) :
    let k := Nat.ceil ((s:ℝ)*(2:ℝ)^n)+1
    (k:ℝ≥0)/(2:ℝ≥0)^n ≤ s+2/(2:ℝ≥0)^n := by
  intro k
  have hpos : (0:ℝ≥0) < (2:ℝ≥0)^n := by positivity
  have h1 : ((Nat.ceil ((s:ℝ)*(2:ℝ)^n) : ℕ) : ℝ) < (s:ℝ)*(2:ℝ)^n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (k:ℝ≥0) ≤ s * (2:ℝ≥0)^n + 2 := by
    rw [← NNReal.coe_le_coe]
    simp only [k]
    push_cast
    linarith
  calc (k:ℝ≥0)/(2:ℝ≥0)^n ≤ (s * (2:ℝ≥0)^n + 2)/(2:ℝ≥0)^n := by gcongr
    _ = s + 2/(2:ℝ≥0)^n := by
      rw [add_div, mul_div_assoc, div_self hpos.ne', mul_one]
