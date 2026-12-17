-- Prove2me | solution 1 for YangMills.SpectralAudit.boundedExp_norm_le_iff_spectrum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:49:34.319571+00:00
-- url     : https://prove2.me/submissions/d99d9fc0-5bca-4b58-9ab9-163c4be465d9

import Definitions.hex_2a.hex_fc.Def_BoundedExp_Defs

open YangMills.SpectralAudit

open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H]

/-- Sharp one-time spectral converse for a bounded self-adjoint operator on
an arbitrary Hilbert space.  A bound at one positive time is equivalent to
the lower spectral bound.  On a chosen nonvacuum sector this is the desired
spectral-gap converse; no discrete-spectrum or eigenvalue hypothesis is used. -/
theorem solution
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {τ m : ℝ} (hτ : 0 < τ) :
    ‖boundedExp A τ‖ ≤ Real.exp (-τ * m) ↔
      ∀ x ∈ spectrum ℝ A, m ≤ x := by
  constructor
  · intro h x hx
    have hpoint : ‖Real.exp (-τ * x)‖ ≤ ‖boundedExp A τ‖ := by
      exact norm_apply_le_norm_cfc (fun x : ℝ => Real.exp (-τ * x)) A hx
        (by fun_prop) hA
    have he : Real.exp (-τ * x) ≤ Real.exp (-τ * m) := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpoint.trans h
    have hexp : -τ * x ≤ -τ * m := Real.exp_le_exp.mp he
    nlinarith
  · intro hspectrum
    apply norm_cfc_le (Real.exp_nonneg _)
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have := hspectrum x hx
    nlinarith
