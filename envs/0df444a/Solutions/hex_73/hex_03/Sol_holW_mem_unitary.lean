-- Prove2me | solution 1 for holW_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:37.510763+00:00
-- url     : https://prove2.me/submissions/aa0f586e-981f-431c-83ba-9866e8c5ec6a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_96.hex_16.Thm_unitary_of_linear_ode_Icc
public import Theorems.hex_d3.hex_2d.Thm_star_coefAng
public import Theorems.hex_47.hex_38.Thm_continuous_coefAng
public import Theorems.hex_9e.hex_e4.Thm_holW_spec

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r : ℝ}
    (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    holW F k r θ ∈ unitary (L2N →L[ℂ] L2N) := by
  obtain ⟨h0, hd⟩ := holW_spec k hU hF hr
  exact unitary_of_linear_ode_Icc (continuous_coefAng k hU hF hr).continuousOn
    (fun t _ => star_coefAng F k r t) h0 hd θ hθ
