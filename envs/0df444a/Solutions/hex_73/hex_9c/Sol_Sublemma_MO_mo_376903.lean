-- Prove2me | solution 1 for Sublemma.MO.mo_376903
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:49.118694+00:00
-- url     : https://prove2.me/submissions/b32e9ab4-b44d-4237-85cc-4966b27a48f9

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped ContDiff

theorem solution : ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ x : ℝ, deriv Φ x ≠ 0) ∧
      (¬ ∃ x : ℝ, Φ x = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Ψ : ℝ → ℝ,
        ContDiff ℝ ∞ Ψ ∧
        (∀ x : ℝ, deriv Ψ x ≠ 0) ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ x : ℝ, dist (Φ x) (Ψ x) = δ) ∧
        (∃ x : ℝ, Ψ x = 0) ∧
        ¬ Nonempty ({x : ℝ // Φ x = 0} ≃ₜ {x : ℝ // Ψ x = 0}) := by
  refine ⟨Real.exp, Real.contDiff_exp, ?_, ?_, ?_⟩
  · intro x
    rw [Real.deriv_exp]
    exact (Real.exp_pos x).ne'
  · rintro ⟨x, hx⟩
    exact (Real.exp_pos x).ne' hx
  · intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    refine ⟨fun x => Real.exp x - δ, Real.contDiff_exp.sub contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro x
      have hd : HasDerivAt (fun t => Real.exp t - δ) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).sub_const δ
      rw [hd.deriv]
      exact (Real.exp_pos x).ne'
    · refine ⟨δ, hδ, half_lt_self hε, fun x => ?_⟩
      rw [Real.dist_eq]
      have : Real.exp x - (Real.exp x - δ) = δ := by ring
      rw [this, abs_of_pos hδ]
    · exact ⟨Real.log δ, by dsimp only; rw [Real.exp_log hδ, sub_self]⟩
    · rintro ⟨e⟩
      have hx := e.symm ⟨Real.log δ, by dsimp only; rw [Real.exp_log hδ, sub_self]⟩
      exact (Real.exp_pos hx.1).ne' hx.2
