-- Prove2me | solution 1 for MeanVarASD.AFSD.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:00:39.46426+00:00
-- url     : https://prove2.me/submissions/1962de71-7fee-4554-8519-a3e09aa6609e

import Mathlib
import Definitions.hex_d9.hex_63.Def_MeanVarASD_AFSD_Defs

open MeanVarASD.AFSD

theorem solution (γ δ : ℝ) (u : ℝ → ℝ) (hu : Differentiable ℝ u) (hδ : u δ = 0)
    (hu' : ∀ x, γ ≤ deriv u x ∧ deriv u x ≤ 1) :
    ∀ x, uL γ δ x ≤ u x ∧ u x ≤ uU γ δ x := by
  have hg : Monotone (fun x => u x - γ * x) := by
    apply monotone_of_deriv_nonneg (hu.sub (differentiable_id.const_mul γ))
    intro x
    rw [deriv_sub (hu x) ((differentiable_id.const_mul γ) x), deriv_const_mul _ differentiableAt_id,
      deriv_id]
    linarith [(hu' x).1]
  have hh : Monotone (fun x => x - u x) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub hu)
    intro x
    rw [deriv_sub differentiableAt_id (hu x), deriv_id]
    linarith [(hu' x).2]
  intro x
  unfold uL uU
  rcases le_total δ x with h | h
  · have h1 := hg h
    have h2 := hh h
    simp only at h1 h2
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> nlinarith
  · have h1 := hg h
    have h2 := hh h
    simp only at h1 h2
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> nlinarith
