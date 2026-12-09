-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteBellmanEpsilonTelescope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:42.573458+00:00
-- url     : https://prove2.me/submissions/a8c7bb71-4f17-47d8-8ba2-497b4273f9b4

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Finite-horizon ε-maximisation loses at most one ε at each date.
This avoids subtracting extended nonnegative integrals. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (cash future : ℕ → Ω → ℝ≥0∞) (ε : ℝ≥0∞)
    (hc : ∀ i, Measurable (cash i))
    (hstep : ∀ i < n,
      (∫⁻ ω, future i ω ∂P) ≤ (∫⁻ ω, cash i ω+future (i+1) ω ∂P)+ε) :
    (∫⁻ ω, future 0 ω ∂P) ≤
      (∫⁻ ω, ∑ i ∈ Finset.range n, cash i ω ∂P)+(∫⁻ ω, future n ω ∂P)+(n:ℝ≥0∞)*ε := by
  have H (k : ℕ) (hk : k ≤ n) :
      (∫⁻ ω, future 0 ω ∂P) ≤
        (∫⁻ ω, ∑ i ∈ Finset.range k, cash i ω ∂P)+(∫⁻ ω, future k ω ∂P)+(k:ℝ≥0∞)*ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k hk
      rw [lintegral_add_left (hc k)] at h
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      calc
        _ ≤ (∫⁻ ω, ∑ i ∈ Finset.range k, cash i ω ∂P) +
            (((∫⁻ ω, cash k ω ∂P)+(∫⁻ ω, future (k+1) ω ∂P))+ε)+(k:ℝ≥0∞)*ε := by
          exact add_le_add_left (add_le_add_right h _) _
        _ = _ := by
          simp_rw [Finset.sum_range_succ]
          rw [lintegral_add_right _ (hc k),Nat.cast_succ,add_mul,one_mul]
          ac_rfl
  exact H n le_rfl
