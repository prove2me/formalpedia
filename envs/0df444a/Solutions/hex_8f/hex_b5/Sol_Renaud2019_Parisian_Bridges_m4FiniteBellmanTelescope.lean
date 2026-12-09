-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteBellmanTelescope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:52.814802+00:00
-- url     : https://prove2.me/submissions/06d3bd70-4b70-4cdc-a49f-6064e3bfd283

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Finite-horizon Bellman upper bounds add without subtraction, so they
remain valid for all nonnegative extended integrals. No Markov property
of the chosen actions is assumed. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (cash future : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ i, Measurable (cash i))
    (hstep : ∀ i < n,
      (∫⁻ ω, (cash i ω + future (i+1) ω) ∂P) ≤ (∫⁻ ω, future i ω ∂P)) :
    (∫⁻ ω, (∑ i ∈ Finset.range n, cash i ω) ∂P) + (∫⁻ ω, future n ω ∂P) ≤
      ∫⁻ ω, future 0 ω ∂P := by
  have H (k : ℕ) (hk : k ≤ n) :
      (∫⁻ ω, (∑ i ∈ Finset.range k, cash i ω) ∂P) + (∫⁻ ω, future k ω ∂P) ≤
        ∫⁻ ω, future 0 ω ∂P := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k hk
      rw [lintegral_add_left (hc k)] at h
      simp_rw [Finset.sum_range_succ]
      rw [lintegral_add_right _ (hc k),add_assoc]
      exact (add_le_add_right h _).trans (ih (Nat.le_of_succ_le hk))
  exact H n le_rfl
