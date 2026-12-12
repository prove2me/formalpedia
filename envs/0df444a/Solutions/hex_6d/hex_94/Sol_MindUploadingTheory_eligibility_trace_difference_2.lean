-- Prove2me | solution 2 for MindUploadingTheory.eligibility_trace_difference
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:48:26.344263+00:00
-- url     : https://prove2.me/submissions/80aa7ed5-97f3-40b3-aa37-bc8d4d292169

import Mathlib

theorem solution
    (τ T : ℝ) (hτ : 0 < τ) (hT : 0 ≤ T)
    (e₁ e₂ ψ : ℝ → ℝ)
    (he₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₁ (-e₁ t / τ + ψ t) t)
    (he₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₂ (-e₂ t / τ + ψ t) t) :
    ∀ t ∈ Set.Icc 0 T,
      e₁ t - e₂ t = (e₁ 0 - e₂ 0) * Real.exp (-t / τ) := by
  have hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => (e₁ t - e₂ t) * Real.exp (t / τ)) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t / τ)) (Real.exp (t / τ) * (1 / τ)) t := by
      have := ((hasDerivAt_id t).div_const τ).exp
      simpa using this
    refine (((he₁ t ht).sub (he₂ t ht)).mul h1).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hc := constant_of_has_deriv_right_zero (f := fun t => (e₁ t - e₂ t) * Real.exp (t / τ)) (a := 0) (b := T)
    (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hw t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
  intro t ht
  have := hc t ht
  simp at this
  have hp : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hq := Real.exp_pos (t / τ)
  calc e₁ t - e₂ t = ((e₁ t - e₂ t) * Real.exp (t / τ)) * Real.exp (-t / τ) := by
        rw [mul_assoc, mul_comm (Real.exp (t/τ)), hp, mul_one]
    _ = _ := by rw [this]
