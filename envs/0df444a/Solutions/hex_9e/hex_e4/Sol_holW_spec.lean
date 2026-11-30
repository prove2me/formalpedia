-- Prove2me | solution 1 for holW_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:37.486202+00:00
-- url     : https://prove2.me/submissions/1e8f20a2-f6f7-44b1-9007-16f5ef738db5

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ad.hex_b9.Thm_exists_linear_ode_Icc
public import Theorems.hex_ab.hex_ea.Thm_opODESol_spec
public import Theorems.hex_47.hex_38.Thm_continuous_coefAng

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r : ℝ}
    (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) :
    holW F k r 0 = 1 ∧ ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt (holW F k r) (coefAng F k r θ * holW F k r θ) (Icc 0 (2 * π)) θ := by
  obtain ⟨W, hW0, hW⟩ := exists_linear_ode_Icc (by positivity : (0 : ℝ) ≤ 2 * π)
    (continuous_coefAng k hU hF hr).continuousOn
  exact opODESol_spec ⟨W, hW0, fun t ht => (hW t ht).hasDerivWithinAt⟩
