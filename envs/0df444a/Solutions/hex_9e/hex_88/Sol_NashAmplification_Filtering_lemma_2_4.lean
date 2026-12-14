-- Prove2me | solution 1 for NashAmplification.Filtering.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:40.621251+00:00
-- url     : https://prove2.me/submissions/4bbb5d65-ddcc-4575-8a30-454461c708af

import Definitions.hex_36.hex_7e.Def_NashAmplification_Filtering_Process

open scoped BigOperators
open NashAmplification.Filtering

noncomputable section

theorem solution {k C t : ℕ} (hk : 2 ≤ k) (hC : 2 ≤ C) (ht : 1 ≤ t)
    {n : Fin k → ℕ} (hn : ∀ r, 0 < n r) (u : Utility n) (hu : BoundedGame u)
    (β Δ : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsSymmetric (C := C) (payoff (t := t) u (1-β/2) (Δ/4)) ∧
    IsBinary (C := C) (payoff (t := t) u (1-β/2) (Δ/4)) := by
  constructor
  · intro π i y
    have hρ : empirical (y ∘ π.symm) = empirical y := by
      funext z
      exact congrArg (fun s : ℝ => s / C)
        (Equiv.sum_comp π.symm (fun j => if y j = z then (1 : ℝ) else 0))
    simp only [payoff, hρ, Function.comp_apply, Equiv.symm_apply_apply]
  · intro i y
    unfold payoff
    split <;> simp
