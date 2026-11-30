-- Prove2me | solution 1 for exp_mul_I_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:36.261432+00:00
-- url     : https://prove2.me/submissions/7b27b1d0-6eea-485d-b0f9-a6cff2d50083

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem solution {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) : exp (θ * I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_pos
  have h1 : (0:ℝ) < n := by nlinarith
  have h2 : (n:ℝ) < 1 := by nlinarith
  have h1' : (0:ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1:ℤ) := by exact_mod_cast h2
  omega
